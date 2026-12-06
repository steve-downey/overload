-- Overload/Object/ReferenceRelations.lean                            -*-lean-*-
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Overload.Object.Relations

/-!
# Pointers held by objects, references and temporaries as relations

`decisions.md#spec-style` gives each mechanism as a relation with one
cited constructor per sentence, a function, and an agreement theorem.
`Overload/Object/Relations.lean` does it for the lifetime rules; this
module does it for the operations that reach an object through another
one:

* `LoadPointer` and `StorePointer`, the lvalue-to-rvalue conversion of an
  object of pointer type and assignment to one ([conv.lval]/3,
  [basic.life]/8, [basic.lval]/10, /11, [dcl.type.cv]/4), with
  `LoadPtrStep` and `StorePtrStep` for the clauses of `step`;
* `Materialize`, the temporary materialization conversion ([conv.rval]/1,
  [class.temporary]/1);
* `Glvalue`, the glvalue a reference initializer denotes, over
  `ConvertedGlvalue`, `ConvertedValue`, `SubobjectGlvalue`,
  `BaseGlvalue`, `CastGlvalue` and `TemporaryAggregate` with
  `HoldMember` ([expr.prim.id.unqual]/12, [expr.ref]/8,
  [dcl.init.ref]/5, [expr.static.cast]/1, /5, [dcl.init.aggr]/5,
  [class.temporary]/6);
* `BindGlvalue` and `BindRef`, reference binding ([dcl.init.ref]/5,
  [dcl.ref]/6, /7, [class.temporary]/6), with `RefStep` for `Op.ref`.
  `BindGlvalue` comes before `Glvalue`, since a temporary aggregate
  binds its member;
* `TemporaryStep` and `EndFullExpressionStep`, a temporary and the end of
  its full-expression ([class.temporary]/4).

`pointer_ops_agree`, `binding_ops_agree` and `temporary_ops_agree` say
that the step relations agree with `step`.

`Behavior.Then` runs a relation after a behaviour, as `>>=` runs a
function, so that a relation can follow a step that may be erroneous. At
the leaves a relation uses the executable parts that are definitions and
not rules: `ptr`, the lookup of a pointer variable; `refMemberThrough`,
`readThrough`, `Site.fate` and `extendTemporary`, which are cited where
they are defined;
and `endBlockPlain`, the block exit, which is shared with `Op.endBlock`
and has no relation form of its own.
-/

namespace Overload.Object

open Machine State

/-- Unfold a function of the machine and reduce it by the facts given,
without normalizing the conditions the facts name. -/
local syntax "reduce_by " "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
local macro_rules
  | `(tactic| reduce_by [$ts,*]) =>
    `(tactic| simp only [$ts,*, Behavior.bind_defined, Behavior.bind_undefined, Behavior.bind_illFormed,
        bne_self_eq_false, bne_iff_ne, ne_eq, Bool.not_true, Bool.not_false, Bool.false_eq_true,
        Bool.true_eq_false, eq_self_iff_true, not_true_eq_false, not_false_eq_true, ↓reduceIte])

/-! ## Sequencing -/

/-- A relation run after a behaviour, as `>>=` runs a function: on what a
defined or erroneous step produced, with an erroneous step's reason
kept; an undefined or ill-formed step stops. A definition and not a
rule: the sequencing of `Behavior.bind` as a relation. -/
inductive Behavior.Then {α β : Type} (R : α → Behavior β → Prop) : Behavior α → Behavior β → Prop where
  | defined {a b} : R a b → Behavior.Then R (.defined a) b
  | erroneous {a w b} : R a b → Behavior.Then R (.erroneous a w) (Behavior.erroneous a w >>= fun _ => b)
  | undefined {w} : Behavior.Then R (.undefined w) (.undefined w)
  | illFormed {w} : Behavior.Then R (.illFormed w) (.illFormed w)

theorem Behavior.then_agrees {α β : Type} {R : α → Behavior β → Prop} {f : α → Behavior β}
    (hR : ∀ a b, R a b ↔ f a = b) (x : Behavior α) (b : Behavior β) :
    Behavior.Then R x b ↔ (x >>= f) = b := by
  constructor
  · intro h
    cases h with
    | defined h => exact (hR _ _).mp h
    | erroneous h => rw [← (hR _ _).mp h]; rfl
    | undefined => rfl
    | illFormed => rfl
  · intro h
    subst h
    cases x with
    | defined a => exact .defined ((hR _ _).mpr rfl)
    | erroneous a w => exact .erroneous ((hR _ _).mpr rfl)
    | undefined w => exact .undefined
    | illFormed w => exact .illFormed

/-- Looking up a pointer variable finds it or names it unbound. -/
theorem ptr_shape (s : State) (x : String) :
    (∃ p, ptr s x = .defined p) ∨ ptr s x = .illFormed (.unbound x) := by
  unfold ptr
  cases s.ptr? x <;> simp

/-! ## Pointers held by objects -/

/-- The lvalue-to-rvalue conversion of an object of pointer type, through
a pointer to it. -/
@[specification]
inductive LoadPointer (m : Model) (s : State) (p : Ptr) : Behavior (State × Loc) → Prop where
  /-- The pointer denotes nothing usable. -/
  | derefUndefined {w} : Deref m s p (.undefined w) → LoadPointer m s p (.undefined w)
  /-- No object of the state. -/
  | noObject {s' o} : Deref m s p (.defined (s', o)) → s'.obj? o = none →
      LoadPointer m s p (.undefined .noObject)
  /-- A member of a union that is not active is outside its lifetime. -/
  | inactive {s' o ob} : Deref m s p (.defined (s', o)) → s'.obj? o = some ob → ob.life ≠ .alive →
      ob.unionMember = true → LoadPointer m s p (.undefined .inactiveMember)
  /-- Accessing an object outside its lifetime is undefined. -/
  | outside {s' o ob} : Deref m s p (.defined (s', o)) → s'.obj? o = some ob → ob.life ≠ .alive →
      ob.unionMember = false → LoadPointer m s p (.undefined .outsideLifetime)
  /-- The object must be type-accessible through the glvalue: here, an
  object of pointer type of the glvalue's type. -/
  | typeInaccessible {s' o ob} : Deref m s p (.defined (s', o)) → s'.obj? o = some ob → ob.life = .alive →
      (Model.isPointer ob.ty && p.ty.stripConst == ob.ty.stripConst) = false →
      LoadPointer m s p (.undefined .typeInaccessible)
  /-- The value contained in the object is the result. -/
  | held {s' o ob l} : Deref m s p (.defined (s', o)) → s'.obj? o = some ob → ob.life = .alive →
      (Model.isPointer ob.ty && p.ty.stripConst == ob.ty.stripConst) = true →
      heldAt s' ob.region ob.offset = some l → LoadPointer m s p (.defined (s', l))
  /-- With no value held, zero bytes are the null pointer value. -/
  | zero {s' o ob} : Deref m s p (.defined (s', o)) → s'.obj? o = some ob → ob.life = .alive →
      (Model.isPointer ob.ty && p.ty.stripConst == ob.ty.stripConst) = true →
      heldAt s' ob.region ob.offset = none →
      (bytesAt s' ob.region ob.offset Model.pointerSize).all (· == Byte.zero) = true →
      LoadPointer m s p (.defined (s', .null))
  /-- An indeterminate value is undefined to read. -/
  | indeterminate {s' o ob} : Deref m s p (.defined (s', o)) → s'.obj? o = some ob → ob.life = .alive →
      (Model.isPointer ob.ty && p.ty.stripConst == ob.ty.stripConst) = true →
      heldAt s' ob.region ob.offset = none →
      (bytesAt s' ob.region ob.offset Model.pointerSize).all (· == Byte.zero) = false →
      (bytesAt s' ob.region ob.offset Model.pointerSize).any (· == Byte.indeterminate) = true →
      LoadPointer m s p (.undefined .indeterminateValue)
  /-- An erroneous value is erroneous to read. -/
  | erroneous {s' o ob} : Deref m s p (.defined (s', o)) → s'.obj? o = some ob → ob.life = .alive →
      (Model.isPointer ob.ty && p.ty.stripConst == ob.ty.stripConst) = true →
      heldAt s' ob.region ob.offset = none →
      (bytesAt s' ob.region ob.offset Model.pointerSize).all (· == Byte.zero) = false →
      (bytesAt s' ob.region ob.offset Model.pointerSize).any (· == Byte.indeterminate) = false →
      (bytesAt s' ob.region ob.offset Model.pointerSize).any (· == Byte.erroneous) = true →
      LoadPointer m s p (.erroneous ({ s' with errors := s'.errors ++ [.erroneousValue] }, .invalid) .erroneousValue)
  /-- Bytes written any other way are not a value of pointer type. -/
  | invalidRepresentation {s' o ob} : Deref m s p (.defined (s', o)) → s'.obj? o = some ob →
      ob.life = .alive → (Model.isPointer ob.ty && p.ty.stripConst == ob.ty.stripConst) = true →
      heldAt s' ob.region ob.offset = none →
      (bytesAt s' ob.region ob.offset Model.pointerSize).all (· == Byte.zero) = false →
      (bytesAt s' ob.region ob.offset Model.pointerSize).any (· == Byte.indeterminate) = false →
      (bytesAt s' ob.region ob.offset Model.pointerSize).any (· == Byte.erroneous) = false →
      LoadPointer m s p (.undefined .invalidRepresentation)

attribute [std rule "basic.life#7"] LoadPointer.derefUndefined LoadPointer.noObject
attribute [std rule "class.union.general#2" "basic.life#8"] LoadPointer.inactive
attribute [std rule "basic.life#8"] LoadPointer.outside
attribute [std rule "basic.lval#11"] LoadPointer.typeInaccessible
attribute [std rule "conv.lval#3"] LoadPointer.held
attribute [std rule "conv.lval#3" "basic.compound#3"] LoadPointer.zero
attribute [std rule "conv.lval#3" "basic.indet#2"] LoadPointer.indeterminate LoadPointer.erroneous
attribute [std rule "basic.compound#3"] LoadPointer.invalidRepresentation

theorem loadPointer_agrees (m : Model) (s : State) (p : Ptr) (b : Behavior (State × Loc)) :
    LoadPointer m s p b ↔ loadThrough m s p = b := by
  constructor
  · intro h
    cases h with
    | derefUndefined hd => reduce_by [loadThrough, (deref_agrees ..).mp hd]
    | noObject hd ho => reduce_by [loadThrough, (deref_agrees ..).mp hd, ho]
    | inactive hd ho hl hu => reduce_by [loadThrough, (deref_agrees ..).mp hd, ho, hl, hu]
    | outside hd ho hl hu => reduce_by [loadThrough, (deref_agrees ..).mp hd, ho, hl, hu]
    | typeInaccessible hd ho hl ht => reduce_by [loadThrough, (deref_agrees ..).mp hd, ho, hl, ht]
    | held hd ho hl ht hh => reduce_by [loadThrough, (deref_agrees ..).mp hd, ho, hl, ht, hh]
    | zero hd ho hl ht hh hz => reduce_by [loadThrough, (deref_agrees ..).mp hd, ho, hl, ht, hh, hz]
    | indeterminate hd ho hl ht hh hz hi => reduce_by [loadThrough, (deref_agrees ..).mp hd, ho, hl, ht, hh, hz, hi]
    | erroneous hd ho hl ht hh hz hi he => reduce_by [loadThrough, (deref_agrees ..).mp hd, ho, hl, ht, hh, hz, hi, he]
    | invalidRepresentation hd ho hl ht hh hz hi he =>
      reduce_by [loadThrough, (deref_agrees ..).mp hd, ho, hl, ht, hh, hz, hi, he]
  · intro h
    subst h
    rcases deref_shape m s p with ⟨⟨s', o⟩, hd⟩ | ⟨w, hd⟩
    · have hr : Deref m s p (.defined (s', o)) := (deref_agrees ..).mpr hd
      rcases ho : s'.obj? o with _ | ob
      · have e : loadThrough m s p = .undefined .noObject := by reduce_by [loadThrough, hd, ho]
        rw [e]; exact .noObject hr ho
      by_cases hl : ob.life = .alive
      · rcases ht : (Model.isPointer ob.ty && p.ty.stripConst == ob.ty.stripConst) with _ | _
        · have e : loadThrough m s p = .undefined .typeInaccessible := by
            reduce_by [loadThrough, hd, ho, hl, ht]
          rw [e]; exact .typeInaccessible hr ho hl ht
        rcases hh : heldAt s' ob.region ob.offset with _ | l
        · rcases hz : (bytesAt s' ob.region ob.offset Model.pointerSize).all (· == Byte.zero) with _ | _
          · rcases hi : (bytesAt s' ob.region ob.offset Model.pointerSize).any (· == Byte.indeterminate) with _ | _
            · rcases he : (bytesAt s' ob.region ob.offset Model.pointerSize).any (· == Byte.erroneous) with _ | _
              · have e : loadThrough m s p = .undefined .invalidRepresentation := by
                  reduce_by [loadThrough, hd, ho, hl, ht, hh, hz, hi, he]
                rw [e]; exact .invalidRepresentation hr ho hl ht hh hz hi he
              · have e : loadThrough m s p =
                    .erroneous ({ s' with errors := s'.errors ++ [.erroneousValue] }, .invalid) .erroneousValue := by
                  reduce_by [loadThrough, hd, ho, hl, ht, hh, hz, hi, he]
                rw [e]; exact .erroneous hr ho hl ht hh hz hi he
            · have e : loadThrough m s p = .undefined .indeterminateValue := by
                reduce_by [loadThrough, hd, ho, hl, ht, hh, hz, hi]
              rw [e]; exact .indeterminate hr ho hl ht hh hz hi
          · have e : loadThrough m s p = .defined (s', .null) := by reduce_by [loadThrough, hd, ho, hl, ht, hh, hz]
            rw [e]; exact .zero hr ho hl ht hh hz
        · have e : loadThrough m s p = .defined (s', l) := by reduce_by [loadThrough, hd, ho, hl, ht, hh]
          rw [e]; exact .held hr ho hl ht hh
      · rcases hu : ob.unionMember with _ | _
        · have e : loadThrough m s p = .undefined .outsideLifetime := by reduce_by [loadThrough, hd, ho, hl, hu]
          rw [e]; exact .outside hr ho hl hu
        · have e : loadThrough m s p = .undefined .inactiveMember := by reduce_by [loadThrough, hd, ho, hl, hu]
          rw [e]; exact .inactive hr ho hl hu
    · have hr : Deref m s p (.undefined w) := (deref_agrees ..).mpr hd
      have e : loadThrough m s p = .undefined w := by reduce_by [loadThrough, hd]
      rw [e]; exact .derefUndefined hr

/-- Assignment to an object of pointer type, through a pointer to it. -/
@[specification]
inductive StorePointer (m : Model) (s : State) (p : Ptr) (l : Loc) : Behavior State → Prop where
  /-- Modifying through a const glvalue is ill-formed. -/
  | constGlvalue : p.ty.isConst = true → StorePointer m s p l (.illFormed .constGlvalue)
  /-- The pointer denotes nothing usable. -/
  | derefUndefined {w} : p.ty.isConst = false → Deref m s p (.undefined w) → StorePointer m s p l (.undefined w)
  /-- No object of the state. -/
  | noObject {s' o} : p.ty.isConst = false → Deref m s p (.defined (s', o)) → s'.obj? o = none →
      StorePointer m s p l (.undefined .noObject)
  /-- A member of a union that is not active is outside its lifetime. -/
  | inactive {s' o ob} : p.ty.isConst = false → Deref m s p (.defined (s', o)) → s'.obj? o = some ob →
      ob.life ≠ .alive → ob.unionMember = true → StorePointer m s p l (.undefined .inactiveMember)
  /-- Modification of an object outside its lifetime is undefined. -/
  | outside {s' o ob} : p.ty.isConst = false → Deref m s p (.defined (s', o)) → s'.obj? o = some ob →
      ob.life ≠ .alive → ob.unionMember = false → StorePointer m s p l (.undefined .outsideLifetime)
  /-- The object must be type-accessible through the glvalue. -/
  | typeInaccessible {s' o ob} : p.ty.isConst = false → Deref m s p (.defined (s', o)) →
      s'.obj? o = some ob → ob.life = .alive →
      (Model.isPointer ob.ty && p.ty.stripConst == ob.ty.stripConst) = false →
      StorePointer m s p l (.undefined .typeInaccessible)
  /-- Any attempt to modify a const object, or a const object's
  subobject, during its lifetime is undefined. -/
  | modifiesConst {s' o ob} : p.ty.isConst = false → Deref m s p (.defined (s', o)) →
      s'.obj? o = some ob → ob.life = .alive →
      (Model.isPointer ob.ty && p.ty.stripConst == ob.ty.stripConst) = true →
      (ob.isConst || (s'.obj? (s'.completeObject o)).any Obj.isConst) = true →
      StorePointer m s p l (.undefined .modifiesConst)
  /-- Otherwise the object's value is replaced by the pointer value. -/
  | stored {s' o ob} : p.ty.isConst = false → Deref m s p (.defined (s', o)) →
      s'.obj? o = some ob → ob.life = .alive →
      (Model.isPointer ob.ty && p.ty.stripConst == ob.ty.stripConst) = true →
      (ob.isConst || (s'.obj? (s'.completeObject o)).any Obj.isConst) = false →
      StorePointer m s p l (.defined (hold s' ob.region ob.offset l))

attribute [std rule "basic.lval#10"] StorePointer.constGlvalue
attribute [std rule "basic.life#7"] StorePointer.derefUndefined StorePointer.noObject
attribute [std rule "class.union.general#2" "basic.life#8"] StorePointer.inactive
attribute [std rule "basic.life#8"] StorePointer.outside
attribute [std rule "basic.lval#11"] StorePointer.typeInaccessible
attribute [std rule "dcl.type.cv#4"] StorePointer.modifiesConst
attribute [std rule "expr.assign#2"] StorePointer.stored

theorem storePointer_agrees (m : Model) (s : State) (p : Ptr) (l : Loc) (b : Behavior State) :
    StorePointer m s p l b ↔ storeThrough m s p l = b := by
  constructor
  · intro h
    cases h with
    | constGlvalue hc => reduce_by [storeThrough, hc]
    | derefUndefined hc hd => reduce_by [storeThrough, hc, (deref_agrees ..).mp hd]
    | noObject hc hd ho => reduce_by [storeThrough, hc, (deref_agrees ..).mp hd, ho]
    | inactive hc hd ho hl hu => reduce_by [storeThrough, hc, (deref_agrees ..).mp hd, ho, hl, hu]
    | outside hc hd ho hl hu => reduce_by [storeThrough, hc, (deref_agrees ..).mp hd, ho, hl, hu]
    | typeInaccessible hc hd ho hl ht => reduce_by [storeThrough, hc, (deref_agrees ..).mp hd, ho, hl, ht]
    | modifiesConst hc hd ho hl ht hk => reduce_by [storeThrough, hc, (deref_agrees ..).mp hd, ho, hl, ht, hk]
    | stored hc hd ho hl ht hk => reduce_by [storeThrough, hc, (deref_agrees ..).mp hd, ho, hl, ht, hk]
  · intro h
    subst h
    rcases hc : p.ty.isConst with _ | _
    · rcases deref_shape m s p with ⟨⟨s', o⟩, hd⟩ | ⟨w, hd⟩
      · have hr : Deref m s p (.defined (s', o)) := (deref_agrees ..).mpr hd
        rcases ho : s'.obj? o with _ | ob
        · have e : storeThrough m s p l = .undefined .noObject := by reduce_by [storeThrough, hc, hd, ho]
          rw [e]; exact .noObject hc hr ho
        by_cases hl : ob.life = .alive
        · rcases ht : (Model.isPointer ob.ty && p.ty.stripConst == ob.ty.stripConst) with _ | _
          · have e : storeThrough m s p l = .undefined .typeInaccessible := by
              reduce_by [storeThrough, hc, hd, ho, hl, ht]
            rw [e]; exact .typeInaccessible hc hr ho hl ht
          rcases hk : (ob.isConst || (s'.obj? (s'.completeObject o)).any Obj.isConst) with _ | _
          · have e : storeThrough m s p l = .defined (hold s' ob.region ob.offset l) := by
              reduce_by [storeThrough, hc, hd, ho, hl, ht, hk]
            rw [e]; exact .stored hc hr ho hl ht hk
          · have e : storeThrough m s p l = .undefined .modifiesConst := by
              reduce_by [storeThrough, hc, hd, ho, hl, ht, hk]
            rw [e]; exact .modifiesConst hc hr ho hl ht hk
        · rcases hu : ob.unionMember with _ | _
          · have e : storeThrough m s p l = .undefined .outsideLifetime := by
              reduce_by [storeThrough, hc, hd, ho, hl, hu]
            rw [e]; exact .outside hc hr ho hl hu
          · have e : storeThrough m s p l = .undefined .inactiveMember := by
              reduce_by [storeThrough, hc, hd, ho, hl, hu]
            rw [e]; exact .inactive hc hr ho hl hu
      · have hr : Deref m s p (.undefined w) := (deref_agrees ..).mpr hd
        have e : storeThrough m s p l = .undefined w := by reduce_by [storeThrough, hc, hd]
        rw [e]; exact .derefUndefined hc hr
    · have e : storeThrough m s p l = .illFormed .constGlvalue := by reduce_by [storeThrough, hc]
      rw [e]; exact .constGlvalue hc

/-- `T* x = *q;`, the clause of `step` for `Op.loadPtr`. -/
@[specification]
inductive LoadPtrStep (m : Model) (s : State) (x q : String) : Behavior State → Prop where
  /-- An identifier is an id-expression only if it has been declared. -/
  | unbound {w} : ptr s q = .illFormed w → LoadPtrStep m s x q (.illFormed w)
  /-- The value loaded is a pointer to the type the loaded object's type
  points to. -/
  | loaded {p b} : ptr s q = .defined p → LoadPointer m s p b →
      LoadPtrStep m s x q (b >>= fun (s, l) =>
        match p.ty.stripConst with
        | .ptr t => .defined (s.setPtr x { ty := t, loc := l })
        | _ => .illFormed .notScalar)

attribute [std rule "expr.prim.id.unqual#1"] LoadPtrStep.unbound
attribute [std rule "conv.lval#1" "basic.compound#3"] LoadPtrStep.loaded

theorem loadPtrStep_agrees (m : Model) (s : State) (x q : String) (b : Behavior State) :
    LoadPtrStep m s x q b ↔ step m s (.loadPtr x q) = b := by
  constructor
  · intro h
    cases h with
    | unbound hp => reduce_by [step, hp]
    | loaded hp hl => reduce_by [step, hp, (loadPointer_agrees ..).mp hl]; rfl
  · intro h
    subst h
    rcases ptr_shape s q with ⟨p, hp⟩ | hp
    · have e : step m s (.loadPtr x q) = (loadThrough m s p >>= fun (s, l) =>
          match p.ty.stripConst with
          | .ptr t => .defined (s.setPtr x { ty := t, loc := l })
          | _ => .illFormed .notScalar) := by reduce_by [step, hp]; rfl
      rw [e]; exact .loaded hp ((loadPointer_agrees ..).mpr rfl)
    · have e : step m s (.loadPtr x q) = .illFormed (.unbound q) := by reduce_by [step, hp]
      rw [e]; exact .unbound hp

/-- `*q = x;`, the clause of `step` for `Op.storePtr`. -/
@[specification]
inductive StorePtrStep (m : Model) (s : State) (q x : String) : Behavior State → Prop where
  /-- An identifier is an id-expression only if it has been declared. -/
  | unbound {w} : ptr s q = .illFormed w → StorePtrStep m s q x (.illFormed w)
  /-- The same, for the right operand. -/
  | valueUnbound {p w} : ptr s q = .defined p → ptr s x = .illFormed w → StorePtrStep m s q x (.illFormed w)
  /-- The object the left operand refers to is modified by replacing its
  value with the right operand's. -/
  | stored {p v b} : ptr s q = .defined p → ptr s x = .defined v → StorePointer m s p v.loc b →
      StorePtrStep m s q x b

attribute [std rule "expr.prim.id.unqual#1"] StorePtrStep.unbound StorePtrStep.valueUnbound
attribute [std rule "expr.assign#2" "basic.lval#10"] StorePtrStep.stored

theorem storePtrStep_agrees (m : Model) (s : State) (q x : String) (b : Behavior State) :
    StorePtrStep m s q x b ↔ step m s (.storePtr q x) = b := by
  constructor
  · intro h
    cases h with
    | unbound hp => reduce_by [step, hp]
    | valueUnbound hp hv => reduce_by [step, hp, hv]
    | stored hp hv hs => reduce_by [step, hp, hv, (storePointer_agrees ..).mp hs]
  · intro h
    subst h
    rcases ptr_shape s q with ⟨p, hp⟩ | hp
    · rcases ptr_shape s x with ⟨v, hv⟩ | hv
      · have e : step m s (.storePtr q x) = storeThrough m s p v.loc := by reduce_by [step, hp, hv]
        rw [e]; exact .stored hp hv ((storePointer_agrees ..).mpr rfl)
      · have e : step m s (.storePtr q x) = .illFormed (.unbound x) := by reduce_by [step, hp, hv]
        rw [e]; exact .valueUnbound hp hv
    · have e : step m s (.storePtr q x) = .illFormed (.unbound q) := by reduce_by [step, hp]
      rw [e]; exact .unbound hp

/-- The relation forms of `Op.loadPtr` and `Op.storePtr` agree with
`step`. -/
theorem pointer_ops_agree (m : Model) (s : State) :
    (∀ x q b, LoadPtrStep m s x q b ↔ step m s (.loadPtr x q) = b) ∧
    (∀ q x b, StorePtrStep m s q x b ↔ step m s (.storePtr q x) = b) :=
  ⟨loadPtrStep_agrees m s, storePtrStep_agrees m s⟩

/-! ## Temporaries -/

/-- The temporary materialization conversion. -/
@[specification]
inductive Materialize (m : Model) (s : State) (ty : Ty) (init : Init) : Behavior (State × ObjId) → Prop where
  /-- Materializing a prvalue of a class whose constructor has a body
  initializes it by that constructor, which the fragment does not run. -/
  | outsideFragment : (m.ctorOf? ty).isSome = true → Materialize m s ty init (.illFormed .outsideFragment)
  /-- A reference element of an aggregate with no initializer is
  ill-formed. -/
  | referenceUninitialized : (m.ctorOf? ty).isSome = false → m.leavesReference ty init = true →
      Materialize m s ty init (.illFormed .referenceUninitialized)
  /-- A prvalue is converted to an xvalue denoting a temporary object, in
  automatic storage of its own whose bytes are erroneous, recorded among
  the temporaries of the full-expression. -/
  | created {s₁ r b} : (m.ctorOf? ty).isSome = false → m.leavesReference ty init = false →
      obtain s .automatic (List.replicate (m.sizeOf ty) Byte.erroneous) false = (s₁, r) →
      CreateObject m s₁ ty r 0 init 1 b →
      Materialize m s ty init (b >>= fun (s, o) => .defined ({ s with temps := s.temps ++ [o] }, o))

attribute [std rule "conv.rval#1" "class.temporary#1"] Materialize.outsideFragment
attribute [std rule "dcl.init.aggr#6"] Materialize.referenceUninitialized
attribute [std rule "conv.rval#1" "class.temporary#1" "basic.indet#1"] Materialize.created

theorem materialize_agrees (m : Model) (s : State) (ty : Ty) (init : Init) (b : Behavior (State × ObjId)) :
    Materialize m s ty init b ↔ materialize m s ty init = b := by
  constructor
  · intro h
    cases h with
    | outsideFragment hc => reduce_by [materialize, hc]
    | referenceUninitialized hc hl => reduce_by [materialize, hc, hl]
    | created hc hl ho hb => reduce_by [materialize, hc, hl, ho, (createObject_agrees ..).mp hb]
  · intro h
    subst h
    rcases hc : (m.ctorOf? ty).isSome with _ | _
    · rcases hl : m.leavesReference ty init with _ | _
      · rcases ho : obtain s .automatic (List.replicate (m.sizeOf ty) Byte.erroneous) false with ⟨s₁, r⟩
        have e : materialize m s ty init =
            (createObject m s₁ ty r 0 init >>= fun (s, o) => .defined ({ s with temps := s.temps ++ [o] }, o)) := by
          reduce_by [materialize, hc, hl, ho]
        rw [e]; exact .created hc hl ho ((createObject_agrees ..).mpr rfl)
      · have e : materialize m s ty init = .illFormed .referenceUninitialized := by reduce_by [materialize, hc, hl]
        rw [e]; exact .referenceUninitialized hc hl
    · have e : materialize m s ty init = .illFormed .outsideFragment := by reduce_by [materialize, hc]
      rw [e]; exact .outsideFragment hc

/-- `T{init}` materialized where no reference binds it, the clause of
`step` for `Op.temporary`. -/
@[specification]
inductive TemporaryStep (m : Model) (s : State) (x : String) (ty : Ty) (init : Init) : Behavior State → Prop where
  /-- A temporary object is created by the temporary materialization
  conversion, and `x` points to it. -/
  | materialized {b} : Materialize m s ty init b →
      TemporaryStep m s x ty init (b >>= fun (s, o) => .defined (s.setPtr x { ty, loc := .object o }))

attribute [std rule "class.temporary#1" "conv.rval#1"] TemporaryStep.materialized

theorem temporaryStep_agrees (m : Model) (s : State) (x : String) (ty : Ty) (init : Init) (b : Behavior State) :
    TemporaryStep m s x ty init b ↔ step m s (.temporary x ty init) = b := by
  constructor
  · intro h
    cases h with
    | materialized hm => reduce_by [step, (materialize_agrees ..).mp hm]
  · intro h
    subst h
    have e : step m s (.temporary x ty init) =
        (materialize m s ty init >>= fun (s, o) => .defined (s.setPtr x { ty, loc := .object o })) := by
      reduce_by [step]
    rw [e]; exact .materialized ((materialize_agrees ..).mpr rfl)

/-- `;`, the clause of `step` for `Op.endFullExpression`. -/
@[specification]
inductive EndFullExpressionStep (m : Model) (s : State) : Behavior State → Prop where
  /-- Temporary objects are destroyed as the last step in evaluating the
  full-expression, in reverse order of their creation: the temporaries
  not extended are the objects of a block of their own, and the block
  exits. -/
  | ends {s'} : fullExpressionBlock s = s' → EndFullExpressionStep m s (endBlockPlain m s')

attribute [std rule "class.temporary#4" "intro.execution#5"] EndFullExpressionStep.ends

theorem endFullExpressionStep_agrees (m : Model) (s : State) (b : Behavior State) :
    EndFullExpressionStep m s b ↔ step m s .endFullExpression = b := by
  constructor
  · intro h
    cases h with
    | ends hs => subst hs; reduce_by [step]
  · intro h
    subst h
    have e : step m s .endFullExpression = endBlockPlain m (fullExpressionBlock s) := by reduce_by [step]
    rw [e]; exact .ends rfl

/-- The relation forms of `Op.temporary` and `Op.endFullExpression`
agree with `step`. -/
theorem temporary_ops_agree (m : Model) (s : State) :
    (∀ x ty init b, TemporaryStep m s x ty init b ↔ step m s (.temporary x ty init) = b) ∧
    (∀ b, EndFullExpressionStep m s b ↔ step m s .endFullExpression = b) :=
  ⟨temporaryStep_agrees m s, endFullExpressionStep_agrees m s⟩

/-! ## The glvalue of a reference initializer -/

/-- The value read for a reference to a scalar of another type. -/
@[specification]
inductive ConvertedValue (m : Model) (ty : Ty) :
    State × Value → Behavior (State × Ptr × Cat × Option ObjId) → Prop where
  /-- The value is converted to a prvalue of the reference's type, which
  is materialized, and the reference binds to the temporary. -/
  | int {s n b} : Materialize m s ty (.scalar n) b →
      ConvertedValue m ty (s, .int n)
        (b >>= fun (s, o) => .defined (s.note .convertedTemporary, { ty, loc := .object o }, .xvalue, some o))
  /-- An indeterminate value is not a value the conversion can produce
  from. -/
  | indeterminate {s} : ConvertedValue m ty (s, .indeterminate) (.undefined .indeterminateValue)
  /-- Nor is an erroneous one. -/
  | erroneous {s} : ConvertedValue m ty (s, .erroneous) (.undefined .indeterminateValue)

attribute [std rule "dcl.init.ref#5" "conv.rval#1"] ConvertedValue.int
attribute [std rule "basic.indet#2"] ConvertedValue.indeterminate ConvertedValue.erroneous

theorem convertedValue_agrees (m : Model) (ty : Ty) (a : State × Value)
    (b : Behavior (State × Ptr × Cat × Option ObjId)) : ConvertedValue m ty a b ↔ convertedValue m ty a = b := by
  constructor
  · intro h
    cases h with
    | int hm => reduce_by [convertedValue, (materialize_agrees ..).mp hm]
    | indeterminate => rfl
    | erroneous => rfl
  · intro h
    subst h
    rcases a with ⟨s, v⟩
    cases v with
    | int n => exact .int ((materialize_agrees ..).mpr rfl)
    | indeterminate => exact .indeterminate
    | erroneous => exact .erroneous

/-- The glvalue of `*p` where a reference to a scalar of another type is
wanted. -/
@[specification]
inductive ConvertedGlvalue (m : Model) (s : State) (ty : Ty) (p : Ptr) :
    Behavior (State × Ptr × Cat × Option ObjId) → Prop where
  /-- The conversion is for two different scalar types; otherwise the
  reference cannot be bound this way. -/
  | cannotBind : (!Model.isScalar ty || !Model.isScalar p.ty || p.ty.stripConst == ty.stripConst) = true →
      ConvertedGlvalue m s ty p (.illFormed .cannotBind)
  /-- The scalar is read and its value converted. -/
  | read {b} : (!Model.isScalar ty || !Model.isScalar p.ty || p.ty.stripConst == ty.stripConst) = false →
      Behavior.Then (ConvertedValue m ty) (readThrough m s p) b → ConvertedGlvalue m s ty p b

attribute [std rule "dcl.init.ref#5"] ConvertedGlvalue.cannotBind
attribute [std rule "dcl.init.ref#5" "conv.lval#1"] ConvertedGlvalue.read

theorem convertedGlvalue_agrees (m : Model) (s : State) (ty : Ty) (p : Ptr)
    (b : Behavior (State × Ptr × Cat × Option ObjId)) :
    ConvertedGlvalue m s ty p b ↔ convertedGlvalue m s ty p = b := by
  have hv := Behavior.then_agrees (convertedValue_agrees m ty) (readThrough m s p)
  constructor
  · intro h
    cases h with
    | cannotBind hc => simp only [convertedGlvalue, hc, ite_true]
    | read hc hr => simp only [convertedGlvalue, hc, Bool.false_eq_true, ite_false]; exact (hv _).mp hr
  · intro h
    subst h
    rcases hc : (!Model.isScalar ty || !Model.isScalar p.ty || p.ty.stripConst == ty.stripConst) with _ | _
    · have e : convertedGlvalue m s ty p = (readThrough m s p >>= convertedValue m ty) := by
        simp only [convertedGlvalue, hc, Bool.false_eq_true, ite_false]
      rw [e]; exact .read hc ((hv _).mpr rfl)
    · have e : convertedGlvalue m s ty p = .illFormed .cannotBind := by simp only [convertedGlvalue, hc, ite_true]
      rw [e]; exact .cannotBind hc

/-- The element of a class glvalue, `e.m`. -/
@[specification]
inductive SubobjectGlvalue (m : Model) (i : Nat) :
    State × Ptr × Cat × Option ObjId → Behavior (State × Ptr × Cat × Option ObjId) → Prop where
  /-- The glvalue denotes nothing usable. -/
  | derefUndefined {s p c origin w} : Deref m s p (.undefined w) →
      SubobjectGlvalue m i (s, p, c, origin) (.undefined w)
  /-- No object of the state. -/
  | noObject {s p c origin s' o} : Deref m s p (.defined (s', o)) → s'.obj? o = none →
      SubobjectGlvalue m i (s, p, c, origin) (.undefined .noObject)
  /-- The object is not of the glvalue's class. -/
  | typeInaccessible {s p c origin s' o ob} : Deref m s p (.defined (s', o)) → s'.obj? o = some ob →
      ob.ty.stripConst ≠ p.ty.stripConst →
      SubobjectGlvalue m i (s, p, c, origin) (.undefined .typeInaccessible)
  /-- A member of an object outside its lifetime, and not under
  construction or destruction, is not to be named. -/
  | outside {s p c origin s' o ob} : Deref m s p (.defined (s', o)) → s'.obj? o = some ob →
      ob.ty.stripConst = p.ty.stripConst →
      (ob.life != .alive && ob.life != .constructing && ob.life != .destructing) = true →
      SubobjectGlvalue m i (s, p, c, origin) (.undefined .outsideLifetime)
  /-- The class has no such element. -/
  | noElement {s p c origin s' o ob} : Deref m s p (.defined (s', o)) → s'.obj? o = some ob →
      ob.ty.stripConst = p.ty.stripConst →
      (ob.life != .alive && ob.life != .constructing && ob.life != .destructing) = false →
      (childrenOf s' o)[i]? = none → SubobjectGlvalue m i (s, p, c, origin) (.illFormed (.unbound "member"))
  /-- The element is no object of the state. -/
  | elementMissing {s p c origin s' o ob k} : Deref m s p (.defined (s', o)) → s'.obj? o = some ob →
      ob.ty.stripConst = p.ty.stripConst →
      (ob.life != .alive && ob.life != .constructing && ob.life != .destructing) = false →
      (childrenOf s' o)[i]? = some k → s'.obj? k = none →
      SubobjectGlvalue m i (s, p, c, origin) (.undefined .noObject)
  /-- `E1.E2` designates the element, an lvalue when `E1` is one and an
  xvalue otherwise, and a temporary expression when `E1` is one. -/
  | element {s p c origin s' o ob k kb} : Deref m s p (.defined (s', o)) → s'.obj? o = some ob →
      ob.ty.stripConst = p.ty.stripConst →
      (ob.life != .alive && ob.life != .constructing && ob.life != .destructing) = false →
      (childrenOf s' o)[i]? = some k → s'.obj? k = some kb →
      SubobjectGlvalue m i (s, p, c, origin)
        (.defined (s', { ty := Reference.memberAccessType p.ty.isConst kb.ty, loc := .object k },
          Reference.memberAccess c kb.ty, origin))

attribute [std rule "basic.life#7"] SubobjectGlvalue.derefUndefined SubobjectGlvalue.noObject
  SubobjectGlvalue.elementMissing
attribute [std rule "basic.lval#11"] SubobjectGlvalue.typeInaccessible
attribute [std rule "basic.life#7" "class.cdtor#1"] SubobjectGlvalue.outside
attribute [std rule "expr.ref#8"] SubobjectGlvalue.noElement
attribute [std rule "expr.ref#8" "class.temporary#6"] SubobjectGlvalue.element

theorem subobjectGlvalue_agrees (m : Model) (i : Nat) (a : State × Ptr × Cat × Option ObjId)
    (b : Behavior (State × Ptr × Cat × Option ObjId)) :
    SubobjectGlvalue m i a b ↔ subobjectGlvalue m i a = b := by
  constructor
  · intro h
    cases h with
    | derefUndefined hd => reduce_by [subobjectGlvalue, (deref_agrees ..).mp hd]
    | noObject hd ho => reduce_by [subobjectGlvalue, (deref_agrees ..).mp hd, ho]
    | typeInaccessible hd ho ht => reduce_by [subobjectGlvalue, (deref_agrees ..).mp hd, ho, ht]
    | outside hd ho ht hl => reduce_by [subobjectGlvalue, (deref_agrees ..).mp hd, ho, ht, hl]
    | noElement hd ho ht hl hk => reduce_by [subobjectGlvalue, (deref_agrees ..).mp hd, ho, ht, hl, hk]
    | elementMissing hd ho ht hl hk hkb => reduce_by [subobjectGlvalue, (deref_agrees ..).mp hd, ho, ht, hl, hk, hkb]
    | element hd ho ht hl hk hkb => reduce_by [subobjectGlvalue, (deref_agrees ..).mp hd, ho, ht, hl, hk, hkb]
  · intro h
    subst h
    rcases a with ⟨s, p, c, origin⟩
    rcases deref_shape m s p with ⟨⟨s', o⟩, hd⟩ | ⟨w, hd⟩
    · have hr : Deref m s p (.defined (s', o)) := (deref_agrees ..).mpr hd
      rcases ho : s'.obj? o with _ | ob
      · have e : subobjectGlvalue m i (s, p, c, origin) = .undefined .noObject := by
          reduce_by [subobjectGlvalue, hd, ho]
        rw [e]; exact .noObject hr ho
      by_cases ht : ob.ty.stripConst = p.ty.stripConst
      · rcases hl : (ob.life != .alive && ob.life != .constructing && ob.life != .destructing) with _ | _
        · rcases hk : (childrenOf s' o)[i]? with _ | k
          · have e : subobjectGlvalue m i (s, p, c, origin) = .illFormed (.unbound "member") := by
              reduce_by [subobjectGlvalue, hd, ho, ht, hl, hk]
            rw [e]; exact .noElement hr ho ht hl hk
          rcases hkb : s'.obj? k with _ | kb
          · have e : subobjectGlvalue m i (s, p, c, origin) = .undefined .noObject := by
              reduce_by [subobjectGlvalue, hd, ho, ht, hl, hk, hkb]
            rw [e]; exact .elementMissing hr ho ht hl hk hkb
          · have e : subobjectGlvalue m i (s, p, c, origin) =
                .defined (s', { ty := Reference.memberAccessType p.ty.isConst kb.ty, loc := .object k },
                  Reference.memberAccess c kb.ty, origin) := by
              reduce_by [subobjectGlvalue, hd, ho, ht, hl, hk, hkb]
            rw [e]; exact .element hr ho ht hl hk hkb
        · have e : subobjectGlvalue m i (s, p, c, origin) = .undefined .outsideLifetime := by
            reduce_by [subobjectGlvalue, hd, ho, ht, hl]
          rw [e]; exact .outside hr ho ht hl
      · have e : subobjectGlvalue m i (s, p, c, origin) = .undefined .typeInaccessible := by
          reduce_by [subobjectGlvalue, hd, ho, ht]
        rw [e]; exact .typeInaccessible hr ho ht
    · have hr : Deref m s p (.undefined w) := (deref_agrees ..).mpr hd
      have e : subobjectGlvalue m i (s, p, c, origin) = .undefined w := by reduce_by [subobjectGlvalue, hd]
      rw [e]; exact .derefUndefined hr

/-- The direct base class of a class glvalue. -/
@[specification]
inductive BaseGlvalue (m : Model) (i : Nat) :
    State × Ptr × Cat × Option ObjId → Behavior (State × Ptr × Cat × Option ObjId) → Prop where
  /-- The class has no such direct base. -/
  | noBase {s p c origin} : ¬ i < m.baseCount p.ty →
      BaseGlvalue m i (s, p, c, origin) (.illFormed (.unbound "base"))
  /-- The base subobject, which is the element `i`, a temporary
  expression when the glvalue is one. -/
  | base {s p c origin b} : i < m.baseCount p.ty → SubobjectGlvalue m i (s, p, c, origin) b →
      BaseGlvalue m i (s, p, c, origin) b

attribute [std rule "class.derived.general#2"] BaseGlvalue.noBase
attribute [std rule "dcl.init.ref#5" "class.temporary#6"] BaseGlvalue.base

theorem baseGlvalue_agrees (m : Model) (i : Nat) (a : State × Ptr × Cat × Option ObjId)
    (b : Behavior (State × Ptr × Cat × Option ObjId)) : BaseGlvalue m i a b ↔ baseGlvalue m i a = b := by
  constructor
  · intro h
    cases h with
    | noBase hn => reduce_by [baseGlvalue, hn]
    | base hi hs => simp only [baseGlvalue, hi, ite_true]; exact (subobjectGlvalue_agrees ..).mp hs
  · intro h
    subst h
    rcases a with ⟨s, p, c, origin⟩
    by_cases hi : i < m.baseCount p.ty
    · have e : baseGlvalue m i (s, p, c, origin) = subobjectGlvalue m i (s, p, c, origin) := by
        simp only [baseGlvalue, hi, ite_true]
      rw [e]; exact .base hi ((subobjectGlvalue_agrees ..).mpr rfl)
    · have e : baseGlvalue m i (s, p, c, origin) = .illFormed (.unbound "base") := by
        simp only [baseGlvalue, hi, ite_false]
      rw [e]; exact .noBase hi

/-- `static_cast<T>(e)` to a reference type, the glvalue of `e` given. -/
@[specification]
inductive CastGlvalue (ty : Ty) :
    State × Ptr × Cat × Option ObjId → Behavior (State × Ptr × Cat × Option ObjId) → Prop where
  /-- Without a user-defined conversion, the reference must bind the
  operand directly. -/
  | cannotBind {s p c origin} : Reference.bindsDirectly ty c p.ty = false →
      CastGlvalue ty (s, p, c, origin) (.illFormed .cannotBind)
  /-- The result designates what the operand does: an lvalue for an
  lvalue reference and an xvalue otherwise, and a temporary expression
  when the operand is one. -/
  | cast {s p c origin} : Reference.bindsDirectly ty c p.ty = true →
      CastGlvalue ty (s, p, c, origin)
        (.defined (s, { p with ty := ty.referred }, Reference.castCategory ty, origin))

attribute [std rule "expr.static.cast#5" "dcl.init.ref#5"] CastGlvalue.cannotBind
attribute [std rule "expr.static.cast#1" "expr.static.cast#5" "class.temporary#6"] CastGlvalue.cast

theorem castGlvalue_agrees (ty : Ty) (a : State × Ptr × Cat × Option ObjId)
    (b : Behavior (State × Ptr × Cat × Option ObjId)) : CastGlvalue ty a b ↔ castGlvalue ty a = b := by
  constructor
  · intro h
    cases h with
    | cannotBind hb => reduce_by [castGlvalue, hb]
    | cast hb => reduce_by [castGlvalue, hb]
  · intro h
    subst h
    rcases a with ⟨s, p, c, origin⟩
    rcases hb : Reference.bindsDirectly ty c p.ty with _ | _
    · have e : castGlvalue ty (s, p, c, origin) = .illFormed .cannotBind := by reduce_by [castGlvalue, hb]
      rw [e]; exact .cannotBind hb
    · have e : castGlvalue ty (s, p, c, origin) =
          .defined (s, { p with ty := ty.referred }, Reference.castCategory ty, origin) := by
        reduce_by [castGlvalue, hb]
      rw [e]; exact .cast hb

/-! ## Reference binding -/

/-- Binding a reference of the collapsed type `ty'` to the glvalue of its
initializer at a site. -/
@[specification]
inductive BindGlvalue (m : Model) (ty' : Ty) (site : Site) :
    State × Ptr × Cat × Option ObjId → Behavior (State × Ty × Loc) → Prop where
  /-- The reference binds directly only to a glvalue of a compatible type
  and an allowed value category. -/
  | cannotBind {s p c origin} : Reference.bindsDirectly ty' c p.ty = false →
      BindGlvalue m ty' site (s, p, c, origin) (.illFormed .cannotBind)
  /-- The glvalue denotes nothing usable. -/
  | derefUndefined {s p c origin w} : Reference.bindsDirectly ty' c p.ty = true → Deref m s p (.undefined w) →
      BindGlvalue m ty' site (s, p, c, origin) (.undefined w)
  /-- No object of the state. -/
  | noObject {s p c origin s' o} : Reference.bindsDirectly ty' c p.ty = true →
      Deref m s p (.defined (s', o)) → s'.obj? o = none →
      BindGlvalue m ty' site (s, p, c, origin) (.undefined .noObject)
  /-- Binding a reference to an object not type-accessible through the
  glvalue is undefined. -/
  | typeInaccessible {s p c origin s' o ob} : Reference.bindsDirectly ty' c p.ty = true →
      Deref m s p (.defined (s', o)) → s'.obj? o = some ob → typeAccessible p.ty ob.ty = false →
      BindGlvalue m ty' site (s, p, c, origin) (.undefined .typeInaccessible)
  /-- The reference binds to the object the glvalue designates. -/
  | direct {s p c s' o ob} : Reference.bindsDirectly ty' c p.ty = true →
      Deref m s p (.defined (s', o)) → s'.obj? o = some ob → typeAccessible p.ty ob.ty = true →
      BindGlvalue m ty' site (s, p, c, none) (.defined (s', ty', .object o))
  /-- A temporary bound to a reference persists for the lifetime of the
  reference: it joins the innermost block, and so, recursively, do the
  temporaries bound to its reference members. -/
  | extended {s p c t s' o ob} : Reference.bindsDirectly ty' c p.ty = true →
      Deref m s p (.defined (s', o)) → s'.obj? o = some ob → typeAccessible p.ty ob.ty = true →
      site.fate = .extended →
      BindGlvalue m ty' site (s, p, c, some t)
        (.defined (extendTemporary (s'.note .lifetimeExtension) t, ty', .object o))
  /-- A temporary bound to a reference member of a temporary aggregate
  persists as long as the aggregate. -/
  | withHolder {s p c t s' o ob} : Reference.bindsDirectly ty' c p.ty = true →
      Deref m s p (.defined (s', o)) → s'.obj? o = some ob → typeAccessible p.ty ob.ty = true →
      site.fate = .withHolder → BindGlvalue m ty' site (s, p, c, some t) (.defined (s', ty', .object o))
  /-- Except where it persists only until the end of the full-expression. -/
  | fullExpression {s p c t s' o ob sp} : Reference.bindsDirectly ty' c p.ty = true →
      Deref m s p (.defined (s', o)) → s'.obj? o = some ob → typeAccessible p.ty ob.ty = true →
      site.fate = .fullExpression sp →
      BindGlvalue m ty' site (s, p, c, some t) (.defined (s'.note sp, ty', .object o))
  /-- Or where the binding is ill-formed. -/
  | illFormedSite {s p c t s' o ob sp} : Reference.bindsDirectly ty' c p.ty = true →
      Deref m s p (.defined (s', o)) → s'.obj? o = some ob → typeAccessible p.ty ob.ty = true →
      site.fate = .illFormed sp →
      BindGlvalue m ty' site (s, p, c, some t) (.illFormed (.bindsTemporary sp))

attribute [std rule "dcl.init.ref#5"] BindGlvalue.cannotBind BindGlvalue.direct
attribute [std rule "basic.life#7"] BindGlvalue.derefUndefined BindGlvalue.noObject
attribute [std rule "dcl.ref#6"] BindGlvalue.typeInaccessible
attribute [std rule "class.temporary#6"] BindGlvalue.extended BindGlvalue.fullExpression
attribute [std rule "class.temporary#6" "basic.life#3"] BindGlvalue.withHolder
attribute [std rule "class.base.init#8" "class.base.init#13" "stmt.return#6"] BindGlvalue.illFormedSite

theorem bindGlvalue_agrees (m : Model) (ty' : Ty) (site : Site) (a : State × Ptr × Cat × Option ObjId)
    (b : Behavior (State × Ty × Loc)) : BindGlvalue m ty' site a b ↔ bindGlvalue m ty' site a = b := by
  constructor
  · intro h
    cases h with
    | cannotBind hb => reduce_by [bindGlvalue, hb]
    | derefUndefined hb hd => reduce_by [bindGlvalue, hb, (deref_agrees ..).mp hd]
    | noObject hb hd ho => reduce_by [bindGlvalue, hb, (deref_agrees ..).mp hd, ho]
    | typeInaccessible hb hd ho ht => reduce_by [bindGlvalue, hb, (deref_agrees ..).mp hd, ho, ht]
    | direct hb hd ho ht => reduce_by [bindGlvalue, hb, (deref_agrees ..).mp hd, ho, ht]
    | extended hb hd ho ht hf => reduce_by [bindGlvalue, hb, (deref_agrees ..).mp hd, ho, ht, hf]
    | withHolder hb hd ho ht hf => reduce_by [bindGlvalue, hb, (deref_agrees ..).mp hd, ho, ht, hf]
    | fullExpression hb hd ho ht hf => reduce_by [bindGlvalue, hb, (deref_agrees ..).mp hd, ho, ht, hf]
    | illFormedSite hb hd ho ht hf => reduce_by [bindGlvalue, hb, (deref_agrees ..).mp hd, ho, ht, hf]
  · intro h
    subst h
    rcases a with ⟨s, p, c, origin⟩
    rcases hb : Reference.bindsDirectly ty' c p.ty with _ | _
    · have e : bindGlvalue m ty' site (s, p, c, origin) = .illFormed .cannotBind := by reduce_by [bindGlvalue, hb]
      rw [e]; exact .cannotBind hb
    rcases deref_shape m s p with ⟨⟨s', o⟩, hd⟩ | ⟨w, hd⟩
    · have hr : Deref m s p (.defined (s', o)) := (deref_agrees ..).mpr hd
      rcases ho : s'.obj? o with _ | ob
      · have e : bindGlvalue m ty' site (s, p, c, origin) = .undefined .noObject := by
          reduce_by [bindGlvalue, hb, hd, ho]
        rw [e]; exact .noObject hb hr ho
      rcases ht : typeAccessible p.ty ob.ty with _ | _
      · have e : bindGlvalue m ty' site (s, p, c, origin) = .undefined .typeInaccessible := by
          reduce_by [bindGlvalue, hb, hd, ho, ht]
        rw [e]; exact .typeInaccessible hb hr ho ht
      rcases origin with _ | t
      · have e : bindGlvalue m ty' site (s, p, c, none) = .defined (s', ty', .object o) := by
          reduce_by [bindGlvalue, hb, hd, ho, ht]
        rw [e]; exact .direct hb hr ho ht
      rcases hf : site.fate with _ | _ | sp | sp
      · have e : bindGlvalue m ty' site (s, p, c, some t) =
            .defined (extendTemporary (s'.note .lifetimeExtension) t, ty', .object o) := by
          reduce_by [bindGlvalue, hb, hd, ho, ht, hf]
        rw [e]; exact .extended hb hr ho ht hf
      · have e : bindGlvalue m ty' site (s, p, c, some t) = .defined (s', ty', .object o) := by
          reduce_by [bindGlvalue, hb, hd, ho, ht, hf]
        rw [e]; exact .withHolder hb hr ho ht hf
      · have e : bindGlvalue m ty' site (s, p, c, some t) = .defined (s'.note sp, ty', .object o) := by
          reduce_by [bindGlvalue, hb, hd, ho, ht, hf]
        rw [e]; exact .fullExpression hb hr ho ht hf
      · have e : bindGlvalue m ty' site (s, p, c, some t) = .illFormed (.bindsTemporary sp) := by
          reduce_by [bindGlvalue, hb, hd, ho, ht, hf]
        rw [e]; exact .illFormedSite hb hr ho ht hf
    · have hr : Deref m s p (.undefined w) := (deref_agrees ..).mpr hd
      have e : bindGlvalue m ty' site (s, p, c, origin) = .undefined w := by reduce_by [bindGlvalue, hb, hd]
      rw [e]; exact .derefUndefined hb hr

/-- The temporary aggregate after its member of reference type is
bound. -/
@[specification]
inductive HoldMember (m : Model) (ty : Ty) (name : String) (origin : Option ObjId) :
    State × Ty × Loc → Behavior (State × Ptr × Cat × Option ObjId) → Prop where
  /-- The aggregate is created in storage of its own, recorded among the
  temporaries of the full-expression, and its member is bound, holding
  the temporary it was bound to. -/
  | created {s rty loc s₁ r b} : obtain s .automatic (List.replicate (m.sizeOf ty) Byte.erroneous) false = (s₁, r) →
      CreateObject m s₁ ty r 0 (.braces []) 1 b →
      HoldMember m ty name origin (s, rty, loc)
        (b >>= fun (s, o) =>
          .defined ({ s with temps := s.temps ++ [o],
                             memberRefs :=
                               s.memberRefs ++ [{ holder := o, name, ty := rty, loc, temporary := origin }] },
            { ty, loc := .object o }, .xvalue, some o))

attribute [std rule "dcl.init.aggr#5" "conv.rval#1" "class.temporary#1"] HoldMember.created

theorem holdMember_agrees (m : Model) (ty : Ty) (name : String) (origin : Option ObjId) (a : State × Ty × Loc)
    (b : Behavior (State × Ptr × Cat × Option ObjId)) :
    HoldMember m ty name origin a b ↔ holdMember m ty name origin a = b := by
  constructor
  · intro h
    cases h with
    | created ho hc => reduce_by [holdMember, ho, (createObject_agrees ..).mp hc]
  · intro h
    subst h
    rcases a with ⟨s, rty, loc⟩
    rcases ho : obtain s .automatic (List.replicate (m.sizeOf ty) Byte.erroneous) false with ⟨s₁, r⟩
    have e : holdMember m ty name origin (s, rty, loc) =
        (createObject m s₁ ty r 0 (.braces []) 1 >>= fun (s, o) =>
          .defined ({ s with temps := s.temps ++ [o],
                             memberRefs :=
                               s.memberRefs ++ [{ holder := o, name, ty := rty, loc, temporary := origin }] },
            { ty, loc := .object o }, .xvalue, some o)) := by
      reduce_by [holdMember, ho]
    rw [e]; exact .created ho ((createObject_agrees ..).mpr rfl)

/-- The temporary aggregate `T{init}`, the glvalue of `init` given. -/
@[specification]
inductive TemporaryAggregate (m : Model) (ty : Ty) (mem : Member) :
    State × Ptr × Cat × Option ObjId → Behavior (State × Ptr × Cat × Option ObjId) → Prop where
  /-- The member is bound where its temporary stays with the aggregate,
  and the aggregate is materialized. -/
  | bound {s p c origin b₁ b} : BindGlvalue m mem.ty .temporaryAggregate (s, p, c, origin) b₁ →
      Behavior.Then (HoldMember m ty mem.name origin) b₁ b → TemporaryAggregate m ty mem (s, p, c, origin) b

attribute [std rule "dcl.init.aggr#5" "class.temporary#6"] TemporaryAggregate.bound

theorem temporaryAggregate_agrees (m : Model) (ty : Ty) (mem : Member) (a : State × Ptr × Cat × Option ObjId)
    (b : Behavior (State × Ptr × Cat × Option ObjId)) :
    TemporaryAggregate m ty mem a b ↔ temporaryAggregate m ty mem a = b := by
  constructor
  · intro h
    cases h with
    | bound hb hh =>
      simp only [temporaryAggregate]
      rw [(bindGlvalue_agrees ..).mp hb]
      exact (Behavior.then_agrees (holdMember_agrees m ty mem.name _) _ _).mp hh
  · intro h
    subst h
    rcases a with ⟨s, p, c, origin⟩
    exact .bound ((bindGlvalue_agrees ..).mpr rfl)
      ((Behavior.then_agrees (holdMember_agrees m ty mem.name _) _ _).mpr rfl)

/-- The glvalue a reference initializer denotes: a pointer to what it
designates, its value category, and the temporary object it was obtained
through, if any. -/
@[specification]
inductive Glvalue (m : Model) (s : State) : RefInit → Behavior (State × Ptr × Cat × Option ObjId) → Prop where
  /-- `*p` is an lvalue. -/
  | lvalue {x} : Glvalue m s (.lvalue x) (ptr s x >>= fun p => .defined (s, p, .lvalue, none))
  /-- `std::move(*p)` is an xvalue. -/
  | xvalue {x} : Glvalue m s (.xvalue x) (ptr s x >>= fun p => .defined (s, p, .xvalue, none))
  /-- An identifier is an id-expression only if it has been declared. -/
  | nameUnbound {r} : s.ref? r = none → Glvalue m s (.name r) (.illFormed (.unbound r))
  /-- A name of a reference is an lvalue designating what it refers to,
  whatever its declared type; the run notes a name of rvalue reference
  type. -/
  | name {r b} : s.ref? r = some b →
      Glvalue m s (.name r)
        (.defined ((match b.ty with | .rref _ => s.note .namedRvalueIsLvalue | _ => s),
          { ty := b.ty.referred, loc := b.loc }, Reference.idExpression false, none))
  /-- A member of reference type is an lvalue designating what it is
  bound to. -/
  | member {x name holder} : Glvalue m s (.member x name holder)
      (ptr s x >>= fun p => refMemberThrough m s p name holder >>= fun (s, p, c) => .defined (s, p, c, none))
  /-- A prvalue is materialized, and the glvalue is a temporary
  expression. -/
  | prvalue {ty init b} : Materialize m s ty init b →
      Glvalue m s (.prvalue ty init) (b >>= fun (s, o) => .defined (s, { ty, loc := .object o }, .xvalue, some o))
  /-- A scalar of another type is converted and materialized. -/
  | converted {x ty b} : Behavior.Then (ConvertedGlvalue m s ty) (ptr s x) b → Glvalue m s (.converted x ty) b
  /-- An element of a class glvalue. -/
  | sub {e i b₁ b} : Glvalue m s e b₁ → Behavior.Then (SubobjectGlvalue m i) b₁ b → Glvalue m s (.sub e i) b
  /-- A direct base of a class glvalue. -/
  | base {e i b₁ b} : Glvalue m s e b₁ → Behavior.Then (BaseGlvalue m i) b₁ b → Glvalue m s (.base e i) b
  /-- A cast to a reference type. -/
  | cast {e ty b₁ b} : Glvalue m s e b₁ → Behavior.Then (CastGlvalue ty) b₁ b → Glvalue m s (.cast e ty) b
  /-- Aggregate initialization is of an aggregate. -/
  | aggregateNotAggregate {ty name e} : m.aggregate ty = false →
      Glvalue m s (.aggregate ty name e) (.illFormed .notAggregate)
  /-- A temporary aggregate here has one member of reference type, the
  one named, and no element holding another: a reference not bound is
  ill-formed. -/
  | aggregateNoMember {ty name e} : m.aggregate ty = true → aggregateMember? m ty name = none →
      Glvalue m s (.aggregate ty name e) (.illFormed .referenceUninitialized)
  /-- A temporary aggregate whose member is bound to the initializer. -/
  | aggregate {ty name e mem b₁ b} : m.aggregate ty = true → aggregateMember? m ty name = some mem →
      Glvalue m s e b₁ → Behavior.Then (TemporaryAggregate m ty mem) b₁ b → Glvalue m s (.aggregate ty name e) b

attribute [std rule "expr.unary.op#1"] Glvalue.lvalue
attribute [std rule "forward#10"] Glvalue.xvalue
attribute [std rule "expr.prim.id.unqual#1"] Glvalue.nameUnbound
attribute [std rule "expr.prim.id.unqual#12" "expr.type#1"] Glvalue.name
attribute [std rule "expr.ref#8"] Glvalue.member
attribute [std rule "conv.rval#1" "class.temporary#6"] Glvalue.prvalue
attribute [std rule "dcl.init.ref#5"] Glvalue.converted
attribute [std rule "expr.ref#8" "class.temporary#6"] Glvalue.sub
attribute [std rule "dcl.init.ref#5" "class.temporary#6"] Glvalue.base
attribute [std rule "expr.static.cast#1" "class.temporary#6"] Glvalue.cast
attribute [std rule "dcl.init.aggr#1"] Glvalue.aggregateNotAggregate
attribute [std rule "dcl.init.aggr#6"] Glvalue.aggregateNoMember
attribute [std rule "dcl.init.aggr#5" "conv.rval#1" "class.temporary#6"] Glvalue.aggregate

theorem glvalue_agrees (m : Model) (s : State) (init : RefInit) (b : Behavior (State × Ptr × Cat × Option ObjId)) :
    Glvalue m s init b ↔ glvalue m s init = b := by
  constructor
  · intro h
    induction h with
    | lvalue => rfl
    | xvalue => rfl
    | nameUnbound hr => reduce_by [glvalue, hr]
    | name hr => reduce_by [glvalue, hr]; rfl
    | member => rfl
    | prvalue hm => reduce_by [glvalue, (materialize_agrees ..).mp hm]
    | converted hc =>
      simp only [glvalue]
      exact (Behavior.then_agrees (convertedGlvalue_agrees m s _) _ _).mp hc
    | sub _ ht ih =>
      simp only [glvalue, ih]
      exact (Behavior.then_agrees (subobjectGlvalue_agrees m _) _ _).mp ht
    | base _ ht ih =>
      simp only [glvalue, ih]
      exact (Behavior.then_agrees (baseGlvalue_agrees m _) _ _).mp ht
    | cast _ ht ih =>
      simp only [glvalue, ih]
      exact (Behavior.then_agrees (castGlvalue_agrees _) _ _).mp ht
    | aggregateNotAggregate ha => reduce_by [glvalue, ha]
    | aggregateNoMember ha hm => reduce_by [glvalue, ha, hm]
    | aggregate ha hm _ ht ih =>
      reduce_by [glvalue, ha, hm, ih]
      exact (Behavior.then_agrees (temporaryAggregate_agrees m _ _) _ _).mp ht
  · intro h
    subst h
    induction init with
    | lvalue x => exact .lvalue
    | xvalue x => exact .xvalue
    | name r =>
      rcases hr : s.ref? r with _ | rb
      · have e : glvalue m s (.name r) = .illFormed (.unbound r) := by reduce_by [glvalue, hr]
        rw [e]; exact .nameUnbound hr
      · have e : glvalue m s (.name r) =
            .defined ((match rb.ty with | .rref _ => s.note .namedRvalueIsLvalue | _ => s),
              { ty := rb.ty.referred, loc := rb.loc }, Reference.idExpression false, none) := by
          reduce_by [glvalue, hr]; rfl
        rw [e]; exact .name hr
    | member x name holder => exact .member
    | prvalue ty init =>
      have e : glvalue m s (.prvalue ty init) =
          (materialize m s ty init >>= fun (s, o) => .defined (s, { ty, loc := .object o }, .xvalue, some o)) := by
        reduce_by [glvalue]
      rw [e]; exact .prvalue ((materialize_agrees ..).mpr rfl)
    | converted x ty =>
      have e : glvalue m s (.converted x ty) = (ptr s x >>= convertedGlvalue m s ty) := by reduce_by [glvalue]
      rw [e]; exact .converted ((Behavior.then_agrees (convertedGlvalue_agrees m s ty) _ _).mpr rfl)
    | sub e i ih =>
      have e' : glvalue m s (.sub e i) = (glvalue m s e >>= subobjectGlvalue m i) := by reduce_by [glvalue]
      rw [e']; exact .sub ih ((Behavior.then_agrees (subobjectGlvalue_agrees m i) _ _).mpr rfl)
    | base e i ih =>
      have e' : glvalue m s (.base e i) = (glvalue m s e >>= baseGlvalue m i) := by reduce_by [glvalue]
      rw [e']; exact .base ih ((Behavior.then_agrees (baseGlvalue_agrees m i) _ _).mpr rfl)
    | cast e ty ih =>
      have e' : glvalue m s (.cast e ty) = (glvalue m s e >>= castGlvalue ty) := by reduce_by [glvalue]
      rw [e']; exact .cast ih ((Behavior.then_agrees (castGlvalue_agrees ty) _ _).mpr rfl)
    | aggregate ty name e ih =>
      rcases ha : m.aggregate ty with _ | _
      · have e' : glvalue m s (.aggregate ty name e) = .illFormed .notAggregate := by reduce_by [glvalue, ha]
        rw [e']; exact .aggregateNotAggregate ha
      rcases hm : aggregateMember? m ty name with _ | mem
      · have e' : glvalue m s (.aggregate ty name e) = .illFormed .referenceUninitialized := by
          reduce_by [glvalue, ha, hm]
        rw [e']; exact .aggregateNoMember ha hm
      · have e' : glvalue m s (.aggregate ty name e) = (glvalue m s e >>= temporaryAggregate m ty mem) := by
          reduce_by [glvalue, ha, hm]
        rw [e']; exact .aggregate ha hm ih ((Behavior.then_agrees (temporaryAggregate_agrees m ty mem) _ _).mpr rfl)

/-- Binding a reference of type `ty` to an initializer at a site. -/
@[specification]
inductive BindRef (m : Model) (s : State) (ty : Ty) (init : RefInit) (site : Site) :
    Behavior (State × Ty × Loc) → Prop where
  /-- A variable declared a reference is initialized as one; a type that
  is no reference after collapsing is not. -/
  | notReference : ty.collapse.isRef = false → BindRef m s ty init site (.illFormed .referenceUninitialized)
  /-- A reference to a reference collapses, and the collapsed reference
  is bound to the glvalue of the initializer. -/
  | bound {g b} : ty.collapse.isRef = true →
      Glvalue m (if ty.collapse == ty then s else s.note .collapsing) init g →
      Behavior.Then (BindGlvalue m ty.collapse site) g b → BindRef m s ty init site b

attribute [std rule "dcl.init.ref#1"] BindRef.notReference
attribute [std rule "dcl.ref#7" "dcl.init.ref#5"] BindRef.bound

theorem bindRef_agrees (m : Model) (s : State) (ty : Ty) (init : RefInit) (site : Site)
    (b : Behavior (State × Ty × Loc)) : BindRef m s ty init site b ↔ bindRef m s ty init site = b := by
  constructor
  · intro h
    cases h with
    | notReference hr => reduce_by [bindRef, hr]
    | bound hr hg hb =>
      simp only [bindRef, hr, Bool.not_true, Bool.false_eq_true, ite_false]
      rw [(glvalue_agrees ..).mp hg]
      exact (Behavior.then_agrees (bindGlvalue_agrees m _ site) _ _).mp hb
  · intro h
    subst h
    rcases hr : ty.collapse.isRef with _ | _
    · have e : bindRef m s ty init site = .illFormed .referenceUninitialized := by reduce_by [bindRef, hr]
      rw [e]; exact .notReference hr
    · have e : bindRef m s ty init site =
          (glvalue m (if ty.collapse == ty then s else s.note .collapsing) init >>= bindGlvalue m ty.collapse site) := by
        simp only [bindRef, hr, Bool.not_true, Bool.false_eq_true, ite_false]
      rw [e]
      exact .bound hr ((glvalue_agrees ..).mpr rfl)
        ((Behavior.then_agrees (bindGlvalue_agrees m _ site) _ _).mpr rfl)

/-- `T& r = init;` at block scope, the clause of `step` for `Op.ref`. -/
@[specification]
inductive RefStep (m : Model) (s : State) (r : String) (ty : Ty) (init : RefInit) : Behavior State → Prop where
  /-- A declaration statement introduces its names into a block. -/
  | noBlock : s.blocks.isEmpty = true → RefStep m s r ty init (.illFormed .noBlock)
  /-- A variable declared a reference is bound to its initializer, and
  names the reference, which is no object. -/
  | bound {b} : s.blocks.isEmpty = false → BindRef m s ty init .variable b →
      RefStep m s r ty init (b >>= fun (s, ty, loc) =>
        .defined { s with refs := { name := r, ty, loc, depth := s.blocks.length } :: s.refs })

attribute [std rule "stmt.dcl#1"] RefStep.noBlock
attribute [std rule "dcl.init.ref#1" "dcl.ref#4"] RefStep.bound

theorem refStep_agrees (m : Model) (s : State) (r : String) (ty : Ty) (init : RefInit) (b : Behavior State) :
    RefStep m s r ty init b ↔ step m s (.ref r ty init) = b := by
  constructor
  · intro h
    cases h with
    | noBlock hb => reduce_by [step, hb]
    | bound hb hr => reduce_by [step, hb, (bindRef_agrees ..).mp hr]
  · intro h
    subst h
    rcases hb : s.blocks.isEmpty with _ | _
    · have e : step m s (.ref r ty init) = (bindRef m s ty init >>= fun (s, ty, loc) =>
          .defined { s with refs := { name := r, ty, loc, depth := s.blocks.length } :: s.refs }) := by
        reduce_by [step, hb]
      rw [e]; exact .bound hb ((bindRef_agrees ..).mpr rfl)
    · have e : step m s (.ref r ty init) = .illFormed .noBlock := by reduce_by [step, hb]
      rw [e]; exact .noBlock hb

/-- The relation form of `Op.ref` agrees with `step`. -/
theorem binding_ops_agree (m : Model) (s : State) :
    ∀ r ty init b, RefStep m s r ty init b ↔ step m s (.ref r ty init) = b :=
  refStep_agrees m s

end Overload.Object
