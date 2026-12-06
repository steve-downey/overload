-- Overload/Lending/EveryRun.lean                                      -*-lean-*-
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Overload.Lending.Warrant

/-!
# The first fact over every run

`Warrant.outlivesOn` checks the warrant's first fact, that a reference
read from a handle outlives the handle's hold, by running three traces.
This module proves it for every trace of a grammar, by induction over
the trace (`decisions.md#warrant-induction`). It is the first proof in
the object model that is not a computation.

**The grammar** is `allowed`, a predicate on single operations, and a
trace is in the grammar when every operation is. In the handle's words
(`Grammar`): make a handle from the lvalue `x`, copy it, assign one to
another, move from it, read through it with `get`, and destroy it by
ending its block. Around those, the operations that name neither the
referent nor its storage: a definition of an `int` or a `Handle`, a
block's entry and exit, a read through any pointer, and a null pointer,
which as a loan is an `int*`. The names matter and are part of the grammar:
`handleNames` are the pointer names the handle side writes, and every
other pointer name is a loan's.

What the grammar leaves out, and why:

- `new`, `delete`, `free`, `memcpy`, placement `new`, the explicit
  destructor call and `std::start_lifetime_as`, which end the referent's
  lifetime, reuse its storage or overwrite a pointer with bytes;
- a write through any pointer, since a loan may write the referent and
  the warrant does not say it will not be written;
- a handle onto another object: an object's address goes only to the
  handle side's names, and a handle's member only receives a loan's
  pointer, so every handle holds the referent or nothing;
- a call of any function but `get`, and references.

**The invariant** is `Inv`: the referent is alive with its value, its
storage is not released, every pointer value an object holds points to
it or is null, every loan points to it or is null, and the handle
side's pointers point to anything but it. The rest of `Inv` is
bookkeeping the frame lemmas need: no other object shares its region,
and no name, block or replacement link reaches it.

**The frame lemmas** are one per operation, `Inv.var` to
`Inv.endBlockPlain` and `Inv.call`, each that `step` keeps `Inv`, and
`Inv.exec` puts them together over `exec` by induction on the fuel. No
frame lemma resisted, so no operation left the grammar for that reason;
what is out is out because the invariant fails across it or does not
speak of it.

**The statement** is `Outlives`: after any trace of the grammar run
from `int* x = new int(7);`, a read through any loan the state holds is
defined and reads 7 unless the loan is null. `handle_outlives_every_run`
proves it for the handle, and `owner_fails_some_run` shows that with
`Owner` for `Handle` it fails on one trace: the owner's destructor
deletes the referent. For a type the model does not define the fact
stays the semantic requirement `Lending.warrant`.
-/

namespace Overload.Lending.EveryRun
open Overload.Object Overload.Object.Machine Overload.Object.State Overload.Object.Pointers

/-- The model of `Warrant`: `Handle`, `Owner` and `get`. -/
abbrev M : Model := Warrant.model

/-- The pointer names the handle side writes: the address of each of the
two handles `w` and `c` and of its pointer member, and the names the
body of `get` gives its parameter and the member. Every other pointer
name is a loan's, or the referent's own `x`. -/
def handleNames : List String := ["w", "w_", "w_p", "c", "c_", "c_p", "pp"]

/-! ## The grammar -/

/-- The definitions the grammar allows: a `Handle` default- or
value-initialized, and an `int` default-, value- or
scalar-initialized. -/
def varOk : Ty → Object.Init → Bool
  | t, .default | t, .value => t == cHandle || t == int
  | t, .scalar _ => t == int
  | _, _ => false

/-- The operations of the grammar. An address or a member pointer goes to
a name of the handle side, and so does an assignment, which is what
copies a handle; a loaded pointer goes to a loan, and only a loan's
pointer, or `x`, is stored into an object. A call is `int& r = get(&h)`. -/
def allowed : Op → Bool
  | .var _ ty init _ count => varOk ty init && count == 1
  | .addr x _ => handleNames.contains x
  | .member x _ _ => handleNames.contains x
  | .loadPtr x _ => !handleNames.contains x
  | .storePtr _ y => !handleNames.contains y
  | .nullPtr x t => handleNames.contains x || t == int
  | .assign d _ => handleNames.contains d
  | .read _ _ => true
  | .call (some r) f [a] [] => f == "get" && !handleNames.contains r && handleNames.contains a
  | .beginBlock => true
  | .endBlock => true
  | _ => false

/-- The grammar with `c` for `Handle`: the same operations, with the
handles made of class `c`. -/
def allowedAs (c : Ty) (op : Op) : Bool :=
  match op with
  | .var x ty init indet count => if ty == c then allowed (.var x cHandle init indet count) else allowed op
  | _ => allowed op

/-- The state after `int* x = new int(7);` in the run's block: what
`run` reaches after the first two operations of `fresh "x" 7 ++ t`
(`run_prefix`). -/
def start : State :=
  { regions := [{ duration := .dynamic, bytes := [.byte 7, .byte 0, .byte 0, .byte 0],
                  implicit := [{ offset := 0, size := 4, epochObjects := 0, epochClock := 2 }] }]
    objects := [{ ty := int, count := 1, region := 0, offset := 0, size := 4, life := .alive }]
    ptrs := [("x", { ty := int, loc := .object 0 })]
    blocks := [[]]
    clock := 2 }

/-- The first fact over every run of a grammar: after any trace of the
grammar run from `int* x = new int(7);`, a read through any loan the
state holds, any pointer named outside `handleNames`, is defined and
reads `7` unless the loan is null. A loan read from a handle that held
`x` is not null, and nothing in the grammar makes it null but naming it
again. -/
def Outlives (g : Op → Bool) : Prop :=
  ∀ t : Trace, (∀ op ∈ t, g op = true) → ∀ s, run M (fresh "x" 7 ++ t) = .defined s →
    ∀ r p, r ∉ handleNames → s.ptr? r = some p → p.loc ≠ .null →
      ∃ s', step M s (.read "v" r) = .defined s' ∧ s'.val? "v" = some (.int 7)

/-! ## The invariant -/

/-- A loan: a pointer to `int` that points to the referent or is null. -/
def OkPtr (ox : ObjId) (p : Ptr) : Prop := p.ty = int ∧ (p.loc = .object ox ∨ p.loc = .null)

/-- A pointer of the handle side: null, invalid, or to an object other
than the referent. -/
def HandlePtr (ox : ObjId) (p : Ptr) : Prop :=
  p.loc = .null ∨ p.loc = .invalid ∨ ∃ o, p.loc = .object o ∧ o ≠ ox

/-- A pointer variable is what its name says it is. -/
def PtrOk (ox : ObjId) (x : String) (p : Ptr) : Prop :=
  (x ∈ handleNames → HandlePtr ox p) ∧ (x ∉ handleNames → OkPtr ox p)

/-- A pointer value an object holds: to the referent, or null. -/
def HeldOk (ox : ObjId) (l : Loc) : Prop := l = .object ox ∨ l = .null

/-- The types of the grammar's objects. -/
def TyOk (t : Ty) : Prop := t = int ∨ t = cHandle ∨ t = pint

/-- The invariant, for the referent `ox` in region `rx` holding `v`. -/
structure Inv (ox : ObjId) (rx : RegionId) (v : Int) (s : State) : Prop where
  /-- The referent is alive, an `int`, a complete object at the start of
  its region, and not replaced. -/
  referent : ∃ ob, s.objects[ox]? = some ob ∧ ob.life = .alive ∧ ob.ty = int ∧ ob.replacedBy = none ∧
    ob.parent = none ∧ ob.region = rx ∧ ob.offset = 0
  /-- It holds `v`. -/
  value : decode "int" (bytesAt s rx 0 4) = some (.int v)
  /-- Its storage is not released. -/
  storage : ∃ rg, s.regions[rx]? = some rg ∧ rg.released = false
  /-- Every pointer value an object holds points to it or is null. -/
  held : ∀ rg ∈ s.regions, ∀ hl ∈ rg.held, HeldOk ox hl.2
  /-- Every pointer variable is a loan or the handle side's. -/
  ptrs : ∀ x p, (x, p) ∈ s.ptrs → PtrOk ox x p
  types : ∀ ob ∈ s.objects, TyOk ob.ty
  /-- No other object is in its region. -/
  apart : ∀ i ob, s.objects[i]? = some ob → i ≠ ox → ob.region ≠ rx
  inRange : ∀ ob ∈ s.objects, ob.region < s.regions.length
  /-- No block will destroy it. -/
  blocks : ∀ b ∈ s.blocks, ox ∉ b
  /-- No object's pointers are redirected to it. -/
  replaced : ∀ ob ∈ s.objects, ob.replacedBy ≠ some ox
  /-- No name denotes it. -/
  names : ∀ n o, (n, o) ∈ s.names → o ≠ ox

/-! ## Behaviour -/

theorem bind_eq_defined {α β : Type} {x : Behavior α} {f : α → Behavior β} {b : β} :
    (x >>= f) = .defined b ↔ ∃ a, x = .defined a ∧ f a = .defined b := by
  constructor
  · intro h
    cases x with
    | defined a => exact ⟨a, rfl, h⟩
    | erroneous a w =>
      change Behavior.bind _ _ = _ at h
      simp only [Behavior.bind] at h
      split at h <;> cases h
    | undefined w => cases h
    | illFormed w => cases h
  · rintro ⟨a, rfl, h⟩; exact h

@[simp] theorem bind_def {α β : Type} (a : α) (f : α → Behavior β) : (Behavior.defined a >>= f) = f a := rfl
@[simp] theorem bind_undef {α β : Type} (w : Why) (f : α → Behavior β) :
    (Behavior.undefined w >>= f) = .undefined w := rfl

/-! ## Frames -/

/-- What a step may do to an object and keep the invariant. -/
def ObjLike (ox : ObjId) (i : Nat) (ob ob' : Obj) : Prop :=
  ob'.ty = ob.ty ∧ ob'.region = ob.region ∧ ob'.offset = ob.offset ∧ ob'.parent = ob.parent ∧
    ob'.replacedBy ≠ some ox ∧ (i = ox → ob'.life = ob.life ∧ ob'.replacedBy = ob.replacedBy)

theorem Inv.of {ox rx v s s'} (h : Inv ox rx v s)
    (hobj : ∀ i ob', s'.objects[i]? = some ob' → ∃ ob, s.objects[i]? = some ob ∧ ObjLike ox i ob ob')
    (hox : ox < s'.objects.length)
    (hreg : s'.regions.length = s.regions.length)
    (hrx : ∀ rg' : Region, s'.regions[rx]? = some rg' → ∃ rg, s.regions[rx]? = some rg ∧ rg'.bytes = rg.bytes ∧
      rg'.released = rg.released)
    (hheld : ∀ rg ∈ s'.regions, ∀ hl ∈ rg.held, HeldOk ox hl.2)
    (hptrs : ∀ x p, (x, p) ∈ s'.ptrs → PtrOk ox x p)
    (hblocks : ∀ b ∈ s'.blocks, ox ∉ b)
    (hnames : ∀ n o, (n, o) ∈ s'.names → o ≠ ox) : Inv ox rx v s' := by
  obtain ⟨⟨ob, hob, h1, h2, h3, h4, h5, h6⟩, hv, ⟨rg, hrg, hrel⟩, -, -, hty, hap, hin, -, hrep, -⟩ := h
  have hmem : ∀ ob' ∈ s'.objects, ∃ i ob, s.objects[i]? = some ob ∧ ObjLike ox i ob ob' := by
    intro ob' hm
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    obtain ⟨ob, h, hl⟩ := hobj i _ (List.getElem?_eq_getElem hi)
    exact ⟨i, ob, h, hl⟩
  have hrx' : ∃ rg', s'.regions[rx]? = some rg' := by
    have : rx < s.regions.length := (List.getElem?_eq_some_iff.mp hrg).1
    exact ⟨_, List.getElem?_eq_getElem (by rw [hreg]; exact this)⟩
  obtain ⟨rg', hrg'⟩ := hrx'
  obtain ⟨rg0, hrg0, hb, hr⟩ := hrx rg' hrg'
  rw [hrg] at hrg0; cases hrg0
  refine ⟨?_, ?_, ⟨rg', hrg', by rw [hr, hrel]⟩, hheld, hptrs, ?_, ?_, ?_, hblocks, ?_, hnames⟩
  · obtain ⟨ob', hob'⟩ : ∃ ob', s'.objects[ox]? = some ob' := ⟨_, List.getElem?_eq_getElem hox⟩
    obtain ⟨ob0, h0, l1, l2, l3, l4, -, l6⟩ := hobj ox ob' hob'
    rw [hob] at h0; cases h0
    obtain ⟨l6a, l6b⟩ := l6 rfl
    exact ⟨ob', hob', by rw [l6a, h1], by rw [l1, h2], by rw [l6b, h3], by rw [l4, h4], by rw [l2, h5],
      by rw [l3, h6]⟩
  · simpa [bytesAt, State.region?, hrg', hb, hrg] using hv
  · intro ob' hm; obtain ⟨i, ob, h, l1, -⟩ := hmem ob' hm; rw [l1]; exact hty ob (List.mem_of_getElem? h)
  · intro i ob' hi hne
    obtain ⟨ob, h, -, l2, -⟩ := hobj i ob' hi
    rw [l2]; exact hap i ob h hne
  · intro ob' hm; obtain ⟨i, ob, h, -, l2, -⟩ := hmem ob' hm; rw [l2, hreg]; exact hin ob (List.mem_of_getElem? h)
  · intro ob' hm; obtain ⟨i, ob, h, -, -, -, -, l5, -⟩ := hmem ob' hm; exact l5

theorem ObjLike.refl {ox rx v} {s s' : State} (h : Inv ox rx v s) (he : s'.objects = s.objects) :
    ∀ i ob', s'.objects[i]? = some ob' → ∃ ob, s.objects[i]? = some ob ∧ ObjLike ox i ob ob' := by
  rw [he]
  exact fun _ ob' hi => ⟨ob', hi, rfl, rfl, rfl, rfl, h.replaced ob' (List.mem_of_getElem? hi), fun _ => ⟨rfl, rfl⟩⟩

theorem Inv.oxLt {ox rx v s} (h : Inv ox rx v s) : ox < s.objects.length := by
  obtain ⟨ob, hob, -⟩ := h.referent
  exact (List.getElem?_eq_some_iff.mp hob).1

theorem Inv.regionsRefl {ox rx v} {s s' : State} (_ : Inv ox rx v s) (he : s'.regions = s.regions) :
    ∀ rg' : Region, s'.regions[rx]? = some rg' → ∃ rg, s.regions[rx]? = some rg ∧ rg'.bytes = rg.bytes ∧
      rg'.released = rg.released := by rw [he]; exact fun rg' h => ⟨rg', h, rfl, rfl⟩

theorem Inv.touch {ox rx v s} (h : Inv ox rx v s) (o : ObjId) : Inv ox rx v (s.touch o) := by
  refine h.of ?_ ?_ rfl (h.regionsRefl rfl) h.held h.ptrs h.blocks h.names
  · intro i ob' hi
    simp only [State.touch, List.getElem?_map, List.getElem?_zipIdx] at hi
    cases hs : s.objects[i]? with
    | none => simp [hs] at hi
    | some ob =>
      simp only [hs, Option.map_some, Option.some.injEq] at hi
      subst hi
      have := h.replaced ob (List.mem_of_getElem? hs)
      refine ⟨ob, rfl, ?_⟩
      split <;> exact ⟨rfl, rfl, rfl, rfl, by simpa using this, fun _ => ⟨rfl, rfl⟩⟩
  · simpa [State.touch] using h.oxLt

theorem Inv.setPtr {ox rx v s} (h : Inv ox rx v s) (x : String) (p : Ptr) (hp : PtrOk ox x p) :
    Inv ox rx v (s.setPtr x p) := by
  refine h.of (ObjLike.refl h rfl) h.oxLt rfl (h.regionsRefl rfl) h.held ?_ h.blocks h.names
  intro y q hm
  simp only [State.setPtr, List.mem_cons, List.mem_filter, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨hm, -⟩
  · exact hp
  · exact h.ptrs y q hm

theorem Inv.setVal {ox rx v s} (h : Inv ox rx v s) (x : String) (w : Value) : Inv ox rx v (s.setVal x w) :=
  h.of (ObjLike.refl h rfl) h.oxLt rfl (h.regionsRefl rfl) h.held h.ptrs h.blocks h.names

theorem Inv.tick {ox rx v s} (h : Inv ox rx v s) : Inv ox rx v { s with clock := s.clock + 1 } :=
  h.of (ObjLike.refl h rfl) h.oxLt rfl (h.regionsRefl rfl) h.held h.ptrs h.blocks h.names

theorem Inv.updateRegion {ox rx v s} (h : Inv ox rx v s) (r : RegionId) (f : Region → Region)
    (hrx : r ≠ rx ∨ ∀ rg, (f rg).bytes = rg.bytes ∧ (f rg).released = rg.released)
    (hheld : ∀ rg ∈ s.regions, ∀ hl ∈ (f rg).held, HeldOk ox hl.2) : Inv ox rx v (s.updateRegion r f) := by
  refine h.of (ObjLike.refl h rfl) h.oxLt (by simp [State.updateRegion]) ?_ ?_ h.ptrs h.blocks h.names
  · intro rg' hrg'
    simp only [State.updateRegion, List.getElem?_map, List.getElem?_zipIdx] at hrg'
    cases hs : s.regions[rx]? with
    | none => simp [hs] at hrg'
    | some rg =>
      simp only [hs, Option.map_some, Option.some.injEq, Nat.zero_add] at hrg'
      subst hrg'
      refine ⟨rg, rfl, ?_⟩
      by_cases hr : rx = r
      · subst hr
        rcases hrx with hrx | hrx
        · exact absurd rfl hrx
        · simp [(hrx rg).1, (hrx rg).2]
      · simp [hr]
  · intro rg' hm l hl
    simp only [State.updateRegion, List.mem_map] at hm
    obtain ⟨⟨rg, i⟩, hi, rfl⟩ := hm
    have hmem : rg ∈ s.regions := by rw [(List.mem_zipIdx hi).2.2]; simp
    by_cases e : i = r
    · simp only [e, beq_self_eq_true, ite_true] at hl
      exact hheld rg hmem l hl
    · simp only [beq_iff_eq, e, ite_false] at hl
      exact h.held rg hmem l hl

theorem Inv.writeBytes {ox rx v s} (h : Inv ox rx v s) (r : RegionId) (off : Nat) (bs : List Byte)
    (hr : r ≠ rx) : Inv ox rx v (writeBytes s r off bs) :=
  h.updateRegion r _ (.inl hr) fun rg hm l hl =>
    h.held rg hm l (List.mem_filter.mp hl).1

theorem Inv.hold {ox rx v s} (h : Inv ox rx v s) (r : RegionId) (off : Nat) (l : Loc) (hr : r ≠ rx)
    (hl : HeldOk ox l) : Inv ox rx v (hold s r off l) := by
  have h1 := h.writeBytes r off (List.replicate Model.pointerSize Byte.indeterminate) hr
  unfold Machine.hold
  refine h1.updateRegion r (fun rg => { rg with held := (off, l) :: rg.held }) (.inl hr)
    fun rg hm x hx => ?_
  simp only [List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact hl
  · exact h1.held rg hm x hx

theorem Inv.copyRange {ox rx v s} (h : Inv ox rx v s) (rs : RegionId) (offs : Nat) (rd : RegionId) (offd n : Nat)
    (hr : rd ≠ rx) : Inv ox rx v (copyRange s rs offs rd offd n) := by
  let carried : List (Nat × Loc) :=
    match s.region? rs with
    | some rg => rg.held.filter fun (h, _) => State.contains offs n h Model.pointerSize
    | none => []
  have hc : ∀ x ∈ carried, HeldOk ox x.2 := by
    intro x hx
    simp only [carried] at hx
    split at hx
    · rename_i rg hrg
      exact h.held rg (List.mem_of_getElem? hrg) x (List.mem_filter.mp hx).1
    · simp at hx
  have h1 := h.writeBytes rd offd (bytesAt s rs offs n) hr
  unfold Machine.copyRange
  refine h1.updateRegion rd (fun rg => { rg with held := carried.map (fun (h, l) => (h - offs + offd, l)) ++ rg.held })
    (.inl hr) fun rg hm x hx => ?_
  simp only [List.mem_append, List.mem_map] at hx
  rcases hx with ⟨y, hy, rfl⟩ | hx
  · exact hc y hy
  · exact h1.held rg hm x hx

/-! ## Objects reached through pointers -/

theorem resolve_go (s : State) : ∀ n o, State.resolve.go s n o = o ∨
    ∃ ob ∈ s.objects, ob.replacedBy = some (State.resolve.go s n o)
  | 0, o => .inl rfl
  | n + 1, o => by
    rcases hob : s.obj? o with _ | ⟨ty, count, region, offset, size, life, parent, isBase, um, _ | o', lu⟩
    · left; simp [State.resolve.go, hob]
    · left; simp [State.resolve.go, hob]
    · have e : State.resolve.go s (n + 1) o = State.resolve.go s n o' := by simp [State.resolve.go, hob]
      rw [e]
      rcases resolve_go s n o' with e' | ⟨ob, hm, he⟩
      · exact .inr ⟨_, List.mem_of_getElem? hob, by simp [e']⟩
      · exact .inr ⟨ob, hm, he⟩

theorem Inv.resolve_ne {ox rx v s} (h : Inv ox rx v s) {o : ObjId} (ho : o ≠ ox) : s.resolve o ≠ ox := by
  unfold State.resolve
  rcases resolve_go s s.objects.length o with e | ⟨ob, hm, he⟩
  · rw [e]; exact ho
  · intro e; rw [e] at he; exact h.replaced ob hm he

theorem Inv.resolve_ox {ox rx v s} (h : Inv ox rx v s) : s.resolve ox = ox := by
  obtain ⟨ob, hob, -, -, h3, -⟩ := h.referent
  have hl : ox < s.objects.length := h.oxLt
  unfold State.resolve
  obtain ⟨n, hn⟩ : ∃ n, s.objects.length = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hl)).symm⟩
  rw [hn]
  simp only [State.resolve.go, State.obj?, hob]
  cases ob; simp_all

def NotStorage (l : Loc) : Prop := ∀ r off, l ≠ .storage r off

theorem PtrOk.notStorage {ox x p} (h : PtrOk ox x p) : NotStorage p.loc := by
  intro r off e
  by_cases hx : x ∈ handleNames
  · rcases h.1 hx with h | h | ⟨o, h, -⟩ <;> rw [e] at h <;> cases h
  · rcases (h.2 hx).2 with h | h <;> rw [e] at h <;> cases h

theorem Inv.ptr_ok {ox rx v s} (h : Inv ox rx v s) {x : String} {p : Ptr} (hp : ptr s x = .defined p) :
    PtrOk ox x p := by
  unfold ptr State.ptr? at hp
  split at hp
  · rename_i q hq
    cases hp
    simp only [Option.map_eq_some_iff] at hq
    obtain ⟨⟨y, q⟩, hf, rfl⟩ := hq
    have := List.find?_some hf
    simp only [beq_iff_eq] at this
    subst this
    exact h.ptrs _ _ (List.mem_of_find?_eq_some hf)
  · cases hp

theorem deref_notStorage {m s p s' o} (hp : NotStorage p.loc) (h : deref m s p = .defined (s', o)) :
    ∃ o₀, p.loc = .object o₀ ∧ o = s.resolve o₀ ∧ s' = s.touch o := by
  unfold deref at h
  split at h
  · rename_i o₀ hl
    cases h
    exact ⟨o₀, hl, rfl, rfl⟩
  · rename_i r off hl; exact absurd hl (hp r off)
  · cases h
  · cases h

theorem touch_obj? (s : State) (o i : ObjId) : ∀ ob, (s.touch o).obj? i = some ob →
    ∃ ob₀, s.obj? i = some ob₀ ∧ ob.ty = ob₀.ty ∧ ob.life = ob₀.life ∧ ob.region = ob₀.region ∧
      ob.offset = ob₀.offset ∧ ob.parent = ob₀.parent ∧ ob.isConst = ob₀.isConst := by
  intro ob hi
  simp only [State.obj?, State.touch, List.getElem?_map, List.getElem?_zipIdx] at hi ⊢
  cases hs : s.objects[i]? with
  | none => simp [hs] at hi
  | some ob₀ =>
    simp only [hs, Option.map_some, Option.some.injEq] at hi
    subst hi
    refine ⟨ob₀, rfl, ?_⟩
    split <;> simp [Obj.isConst]

/-! ## The operations of the grammar -/

theorem readThrough_state {m s p s' w} (hp : NotStorage p.loc) (hr : readThrough m s p = .defined (s', w)) :
    ∃ o, s' = s.touch o := by
  unfold Machine.readThrough at hr
  obtain ⟨⟨s1, o⟩, hd, hr⟩ := bind_eq_defined.mp hr
  obtain ⟨o₀, -, -, rfl⟩ := deref_notStorage hp hd
  refine ⟨o, ?_⟩
  simp only at hr
  split at hr
  · cases hr
  · split at hr
    · cases hr
    · split at hr
      · cases hr
      · split at hr
        · cases hr
        · split at hr <;> (try split at hr) <;> first | cases hr; rfl | cases hr

theorem Inv.heldAt {ox rx v s} (h : Inv ox rx v s) {r off l} (hl : Machine.heldAt s r off = some l) : HeldOk ox l := by
  unfold Machine.heldAt at hl
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hl
  obtain ⟨rg, hrg, hl, hf, rfl⟩ := hl
  exact h.held rg (List.mem_of_getElem? hrg) _ (List.mem_of_find?_eq_some hf)

theorem Inv.obj_ty {ox rx v s} (h : Inv ox rx v s) {o ob} (hob : s.obj? o = some ob) : TyOk ob.ty :=
  h.types ob (List.mem_of_getElem? hob)

theorem loadThrough_state {ox rx v m s p s' l} (h : Inv ox rx v s) (hp : NotStorage p.loc)
    (hr : loadThrough m s p = .defined (s', l)) :
    ∃ o ob, s' = s.touch o ∧ s'.obj? o = some ob ∧ Model.isPointer ob.ty = true ∧
      p.ty.stripConst = ob.ty.stripConst ∧ HeldOk ox l := by
  unfold Machine.loadThrough at hr
  obtain ⟨⟨s1, o⟩, hd, hr⟩ := bind_eq_defined.mp hr
  obtain ⟨o₀, -, -, rfl⟩ := deref_notStorage hp hd
  have ht := h.touch o
  simp only at hr
  split at hr
  · cases hr
  · rename_i ob hob
    split at hr
    · cases hr
    · split at hr
      · cases hr
      · rename_i hc
        simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at hc
        refine ⟨o, ob, ?_⟩
        split at hr
        · cases hr; exact ⟨rfl, hob, hc.1, hc.2, ht.heldAt (by assumption)⟩
        · split at hr
          · cases hr; exact ⟨rfl, hob, hc.1, hc.2, .inr rfl⟩
          · split at hr
            · cases hr
            · split at hr <;> cases hr

theorem pointer_ty {t : Ty} (ht : TyOk t) (hp : Model.isPointer t = true) : t = pint := by
  rcases ht with rfl | rfl | rfl <;> first | rfl | (exfalso; revert hp; decide)

theorem Inv.loadPtr {ox rx v s x q s'} (h : Inv ox rx v s) (hx : x ∉ handleNames)
    (hs : step M s (.loadPtr x q) = .defined s') : Inv ox rx v s' := by
  simp only [step] at hs
  obtain ⟨p, hp, hs⟩ := bind_eq_defined.mp hs
  obtain ⟨⟨s1, l⟩, hl, hs⟩ := bind_eq_defined.mp hs
  obtain ⟨o, ob, rfl, hob, hptr, hty, hheld⟩ := loadThrough_state h (h.ptr_ok hp).notStorage hl
  have := pointer_ty ((h.touch o).obj_ty hob) hptr
  rw [this] at hty
  simp only [hty] at hs
  cases hs
  exact (h.touch o).setPtr _ _ ⟨fun hx' => absurd hx' hx, fun _ => ⟨rfl, hheld⟩⟩

theorem Inv.read {ox rx v s x q s'} (h : Inv ox rx v s) (hs : step M s (.read x q) = .defined s') :
    Inv ox rx v s' := by
  simp only [step] at hs
  obtain ⟨p, hp, hs⟩ := bind_eq_defined.mp hs
  obtain ⟨⟨s1, w⟩, hr, hs⟩ := bind_eq_defined.mp hs
  obtain ⟨o, rfl⟩ := readThrough_state (h.ptr_ok hp).notStorage hr
  cases hs
  exact (h.touch o).setVal _ _

theorem Inv.nullPtr {ox rx v s x t s'} (h : Inv ox rx v s) (hx : x ∈ handleNames ∨ t = int)
    (hs : step M s (.nullPtr x t) = .defined s') : Inv ox rx v s' := by
  simp only [step] at hs
  cases hs
  refine h.setPtr _ _ ⟨fun _ => .inl rfl, fun hx' => ⟨?_, .inr rfl⟩⟩
  rcases hx with hx | hx
  · exact absurd hx hx'
  · exact hx

theorem Inv.ne_of_pointer {ox rx v s o ob} (h : Inv ox rx v s) (hob : s.obj? o = some ob)
    (hp : Model.isPointer ob.ty = true) : o ≠ ox := by
  rintro rfl
  obtain ⟨ob', hob', -, hty, -⟩ := h.referent
  simp only [State.obj?] at hob
  rw [hob] at hob'; cases hob'
  rw [hty] at hp; revert hp; decide

theorem Inv.region_ne {ox rx v s o ob} (h : Inv ox rx v s) (hob : s.obj? o = some ob) (ho : o ≠ ox) :
    ob.region ≠ rx := h.apart o ob hob ho

theorem Inv.storePtr {ox rx v s q x s'} (h : Inv ox rx v s) (hx : x ∉ handleNames)
    (hs : step M s (.storePtr q x) = .defined s') : Inv ox rx v s' := by
  simp only [step] at hs
  obtain ⟨p, hp, hs⟩ := bind_eq_defined.mp hs
  obtain ⟨w, hw, hs⟩ := bind_eq_defined.mp hs
  have hwok := ((h.ptr_ok hw).2 hx).2
  unfold Machine.storeThrough at hs
  split at hs
  · cases hs
  · obtain ⟨⟨s1, o⟩, hd, hs⟩ := bind_eq_defined.mp hs
    obtain ⟨o₀, -, -, rfl⟩ := deref_notStorage (h.ptr_ok hp).notStorage hd
    have ht := h.touch o
    simp only at hs
    split at hs
    · cases hs
    · rename_i ob hob
      split at hs
      · cases hs
      · split at hs
        · cases hs
        · rename_i hc
          split at hs
          · cases hs
          · cases hs
            simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at hc
            exact ht.hold _ _ _ (ht.region_ne hob (ht.ne_of_pointer hob hc.1)) hwok

theorem Inv.assign {ox rx v s d src s'} (h : Inv ox rx v s) (hd : d ∈ handleNames)
    (hs : step M s (.assign d src) = .defined s') : Inv ox rx v s' := by
  simp only [step] at hs
  obtain ⟨pd, hpd, hs⟩ := bind_eq_defined.mp hs
  obtain ⟨ps, hps, hs⟩ := bind_eq_defined.mp hs
  have hdok := (h.ptr_ok hpd).1 hd
  unfold Machine.assignThrough at hs
  split at hs
  · cases hs
  · obtain ⟨⟨s1, od⟩, hd1, hs⟩ := bind_eq_defined.mp hs
    obtain ⟨o₀, hl, rfl, rfl⟩ := deref_notStorage (h.ptr_ok hpd).notStorage hd1
    have hne : s.resolve o₀ ≠ ox := by
      rcases hdok with e | e | ⟨o, e, hne⟩ <;> rw [hl] at e <;> cases e
      exact h.resolve_ne hne
    have h1 := h.touch (s.resolve o₀)
    simp only at hs
    obtain ⟨⟨s2, os⟩, hd2, hs⟩ := bind_eq_defined.mp hs
    obtain ⟨o₁, -, -, rfl⟩ := deref_notStorage (h.ptr_ok hps).notStorage hd2
    have h2 := h1.touch os
    simp only at hs
    split at hs
    · rename_i dd c hdd hc
      split at hs
      · cases hs
      · split at hs
        · cases hs
        · split at hs
          · cases hs
          · split at hs
            · cases hs
            · cases hs
              exact h2.copyRange _ _ _ _ _ (h2.region_ne hdd hne)
    · cases hs

theorem childrenOf_parent {s : State} {o c : ObjId} (hc : c ∈ childrenOf s o) :
    ∃ ob, s.obj? c = some ob ∧ ob.parent = some o := by
  simp only [childrenOf, List.mem_map, List.mem_filter, beq_iff_eq] at hc
  obtain ⟨⟨ob, i⟩, ⟨hi, hp⟩, rfl⟩ := hc
  obtain ⟨-, hlt, e⟩ := List.mem_zipIdx hi
  refine ⟨ob, ?_, hp⟩
  simp only [State.obj?, Nat.sub_zero] at e ⊢
  rw [e]; simp

theorem Inv.member {ox rx v s x q i s'} (h : Inv ox rx v s) (hx : x ∈ handleNames)
    (hs : step M s (.member x q i) = .defined s') : Inv ox rx v s' := by
  simp only [step] at hs
  obtain ⟨p, hp, hs⟩ := bind_eq_defined.mp hs
  obtain ⟨⟨s1, o⟩, hd, hs⟩ := bind_eq_defined.mp hs
  obtain ⟨o₀, -, -, rfl⟩ := deref_notStorage (h.ptr_ok hp).notStorage hd
  have h1 := h.touch o
  simp only at hs
  split at hs
  · cases hs
  · split at hs
    · cases hs
    · split at hs
      · cases hs
      · split at hs
        · rename_i c hc
          split at hs
          · rename_i cb hcb
            cases hs
            refine h1.setPtr _ _ ⟨fun _ => .inr (.inr ⟨c, rfl, ?_⟩), fun hx' => absurd hx hx'⟩
            rintro rfl
            obtain ⟨ob, hob, hpar⟩ := childrenOf_parent (List.mem_of_getElem? hc)
            obtain ⟨ob', hob', -, -, -, hpar', -⟩ := h1.referent
            simp only [State.obj?] at hob
            rw [hob] at hob'; cases hob'
            rw [hpar] at hpar'; cases hpar'
          · cases hs
        · cases hs

theorem Inv.addr {ox rx v s x n s'} (h : Inv ox rx v s) (hx : x ∈ handleNames)
    (hs : step M s (.addr x n) = .defined s') : Inv ox rx v s' := by
  simp only [step] at hs
  split at hs
  · rename_i o hn
    split at hs
    · cases hs
      refine h.setPtr _ _ ⟨fun _ => .inr (.inr ⟨_, rfl, h.resolve_ne ?_⟩), fun hx' => absurd hx hx'⟩
      simp only [State.name?, Option.map_eq_some_iff] at hn
      obtain ⟨⟨n', o'⟩, hf, rfl⟩ := hn
      exact h.names _ _ (List.mem_of_find?_eq_some hf)
    · cases hs
  · cases hs

/-! ## Block exit -/

theorem Inv.locAddress_ox {ox rx v s} (h : Inv ox rx v s) : s.locAddress (.object ox) = some (rx, 0) := by
  obtain ⟨ob, hob, -, -, -, -, h5, h6⟩ := h.referent
  simp [State.locAddress, State.address, State.obj?, hob, h5, h6]

theorem Inv.release {ox rx v s} (h : Inv ox rx v s) (r : RegionId) (hr : r ≠ rx) :
    Inv ox rx v (release s r) := by
  have h1 := h.updateRegion r (fun rg => { rg with released := true }) (.inl hr) (fun rg hm l hl => h.held rg hm l hl)
  generalize hs1 : s.updateRegion r (fun rg => { rg with released := true }) = s1 at h1
  -- the objects
  let s2 : State := { s1 with objects := s1.objects.map fun (ob : Obj) =>
    if ob.region == r && ob.life == Life.alive then { ob with life := .ended } else ob }
  have h2 : Inv ox rx v s2 := by
    refine h1.of ?_ (by simpa [s2] using h1.oxLt) rfl (h1.regionsRefl rfl) h1.held h1.ptrs h1.blocks h1.names
    intro i ob' hi
    simp only [s2, List.getElem?_map] at hi
    cases hs : s1.objects[i]? with
    | none => simp [hs] at hi
    | some ob =>
      simp only [hs, Option.map_some, Option.some.injEq] at hi
      subst hi
      have := h1.replaced ob (List.mem_of_getElem? hs)
      refine ⟨ob, rfl, ?_⟩
      split
      · rename_i hc
        refine ⟨rfl, rfl, rfl, rfl, this, fun e => ?_⟩
        subst e
        obtain ⟨ob', hob', -, -, -, -, h5, -⟩ := h1.referent
        rw [hs] at hob'; cases hob'
        simp [h5] at hc; exact absurd hc.1.symm hr
      · exact ⟨rfl, rfl, rfl, rfl, this, fun _ => ⟨rfl, rfl⟩⟩
  have hla := h2.locAddress_ox
  have hkeep : ∀ t : State, t.objects = s2.objects → ∀ l r' off, HeldOk ox l →
      t.locAddress l = some (r', off) → r' ≠ r := by
    rintro t ht l r' off (rfl | rfl) ha
    · have : t.locAddress (.object ox) = s2.locAddress (.object ox) := by
        simp [State.locAddress, State.address, State.obj?, ht]
      rw [this, hla] at ha; cases ha; exact Ne.symm hr
    · simp [State.locAddress] at ha
  unfold Machine.release
  rw [hs1]
  refine h2.of (ObjLike.refl h2 rfl) h2.oxLt (by simp [s2]) ?_ ?_ ?_ h2.blocks h2.names
  · intro rg' hrg'
    simp only [List.getElem?_map] at hrg'
    cases hs : s2.regions[rx]? with
    | none => simp [s2, hs] at hrg'
    | some rg =>
      simp only [s2] at hs
      simp only [hs, Option.map_some, Option.some.injEq] at hrg'
      subst hrg'
      refine ⟨rg, rfl, ?_⟩
      split <;> simp
  · intro rg' hm x hx
    simp only [List.mem_map] at hm
    obtain ⟨rg, hrg, rfl⟩ := hm
    have hheld := h2.held rg hrg
    split at hx
    · exact hheld x hx
    · simp only [List.mem_map] at hx
      obtain ⟨⟨hh, l⟩, hl, rfl⟩ := hx
      have hok := hheld _ hl
      split
      · rename_i r' off ha
        have hne := hkeep _ rfl l r' off hok ha
        simp only [beq_iff_eq, hne, ite_false]; exact hok
      · exact hok
  · intro x p hm
    simp only [List.mem_map] at hm
    obtain ⟨⟨y, q⟩, hq, he⟩ := hm
    have hok := h2.ptrs y q hq
    simp only at he
    split at he
    · rename_i r' off ha
      split at he
      · cases he
        refine ⟨fun _ => .inr (.inl rfl), fun hy => ?_⟩
        rename_i hrr
        have hne := hkeep _ rfl _ r' off (hok.2 hy).2 ha
        simp at hrr; exact absurd hrr hne
      · cases he; exact hok
    · cases he; exact hok

theorem TyOk.trivialDtor {t : Ty} (h : TyOk t) : M.nontrivialDtor t = false ∧ M.runsDtorBody t = false := by
  rcases h with rfl | rfl | rfl <;> decide

theorem Inv.endBlockPlain {ox rx v s s'} (h : Inv ox rx v s) (hs : endBlockPlain M s = .defined s') :
    Inv ox rx v s' := by
  unfold Machine.endBlockPlain at hs
  split at hs
  · cases hs
  · rename_i b bs hb
    have h0 : Inv ox rx v { s.endRefs with blocks := bs } :=
      h.of (ObjLike.refl h rfl) h.oxLt rfl (h.regionsRefl rfl) h.held h.ptrs
        (fun b' hb' => h.blocks b' (by rw [hb]; exact List.mem_cons_of_mem _ hb')) h.names
    have hbox : ox ∉ b := h.blocks b (by rw [hb]; exact List.mem_cons_self)
    generalize { s.endRefs with blocks := bs } = s0 at h0 hs
    have key : ∀ {f : Behavior State → ObjId → Behavior State} (l : List ObjId),
        (∀ o, f (.defined s0) o = .defined s0) → l.foldl f (.defined s0) = .defined s0 := by
      intro f l hf
      induction l with
      | nil => rfl
      | cons o l ih => rw [List.foldl_cons, hf]; exact ih
    dsimp only at hs
    rw [key] at hs
    · simp only [bind_def, Behavior.defined.injEq] at hs
      subst hs
      clear key hb
      induction b generalizing s0 with
      | nil => exact h0
      | cons o l ih =>
        simp only [List.foldl_cons]
        apply ih (fun e => hbox (List.mem_cons_of_mem _ e))
        split
        · rename_i ob hob
          exact h0.release _ (h0.region_ne hob (fun e => hbox (e ▸ List.mem_cons_self)))
        · exact h0
    · intro o
      simp only [bind_def]
      split
      · rename_i ob hob
        rw [(h0.obj_ty hob).trivialDtor.1]; rfl
      · rfl

theorem Inv.blockRunsDtorBody {ox rx v s} (h : Inv ox rx v s) : blockRunsDtorBody M s = false := by
  unfold Machine.blockRunsDtorBody
  split
  · rw [List.any_eq_false]
    intro o _
    cases hob : s.obj? o with
    | none => simp
    | some ob => simp [(h.obj_ty hob).trivialDtor.2]
  · rfl

/-! ## Creation -/


/-- A `Handle` created at the start of region `r`, and its member, whose
parent is `p`. -/
def obHandle (r : RegionId) : Obj := { ty := cHandle, count := 1, region := r, offset := 0, size := 8, life := .alive }
def obMember (r : RegionId) (p : ObjId) : Obj :=
  { ty := pint, count := 1, region := r, offset := 0, size := 8, life := .alive, parent := some p }
def obInt (r : RegionId) : Obj := { ty := int, count := 1, region := r, offset := 0, size := 4, life := .alive }

theorem create_handle (s : State) (r : RegionId) :
    create M s cHandle 1 r 0 none .alive =
      ({ s with objects := s.objects ++ [obHandle r, obMember r s.objects.length] }, s.objects.length) := by
  have h1 : M.depth = 13 := by decide
  have h2 : M.layout cHandle = [(pint, 0)] := by decide
  have h3 : M.layout pint = [] := by decide
  have h4 : M.sizeOf cHandle = 8 := by decide
  have h5 : M.sizeOf pint = 8 := by decide
  have h6 : M.baseCount cHandle = 0 := by decide
  have h7 : M.isUnion cHandle = false := by decide
  have h8 : M.isUnion pint = false := by decide
  have h9 : M.baseCount pint = 0 := by decide
  simp [create, createWithin, obHandle, obMember, h1, h2, h3, h4, h5, h6, h7, h8, h9]

theorem create_int (s : State) (r : RegionId) :
    create M s int 1 r 0 none .alive = ({ s with objects := s.objects ++ [obInt r] }, s.objects.length) := by
  have h1 : M.depth = 13 := by decide
  have h3 : M.layout int = [] := by decide
  have h5 : M.sizeOf int = 4 := by decide
  have h8 : M.isUnion int = false := by decide
  have h9 : M.baseCount int = 0 := by decide
  simp [create, createWithin, obInt, h1, h3, h5, h8, h9]

theorem applyInit_ok (s : State) (o : ObjId) (r : RegionId) (ty : Ty) (init : Object.Init) (h : varOk ty init = true) :
    applyInit M s o ty r 0 init = .defined s ∨ ∃ bs, applyInit M s o ty r 0 init = .defined (writeBytes s r 0 bs) := by
  have a1 : M.userProvidedDefaultCtor cHandle = false := by decide
  have a2 : M.userProvidedDefaultCtor int = false := by decide
  have a3 : M.isUnion cHandle = false := by decide
  have a4 : M.isUnion int = false := by decide
  have a5 : M.hasDefaultCtor cHandle = true := by decide
  have a6 : M.layout cHandle = [(pint, 0)] := by decide
  have a7 : M.baseCount cHandle = 0 := by decide
  have a8 : ((M.membersOf cHandle)[0]?.any (·.init)) = false := by decide
  have a9 : M.ctorInitsOf cHandle = [] := by decide
  have a0 : int.isIntegral = true := by decide
  cases init with
  | default =>
    simp only [varOk, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | rfl
    · left; simp [applyInit, defaultInit, a3, a5, a6, a7, a8, a9, Model.isScalar, Model.isPointer]
    · left; simp [applyInit, defaultInit, Model.isScalar, a0]
  | value =>
    simp only [varOk, Bool.or_eq_true, beq_iff_eq] at h
    right
    rcases h with rfl | rfl
    · refine ⟨List.replicate (M.sizeOf cHandle) Byte.zero, ?_⟩
      simp [applyInit, defaultInit, zeroInit, a1, a3, a5, a6, a7, a8, a9, Model.isScalar, Model.isPointer]
    · refine ⟨List.replicate (M.sizeOf int) Byte.zero, ?_⟩
      simp [applyInit, defaultInit, zeroInit, a2, a4, Model.isScalar, a0]
  | scalar n =>
    simp only [varOk, beq_iff_eq] at h
    subst h
    right
    exact ⟨encode n (integerSize (scalarName int)), by simp [applyInit, Model.isScalar, a0]⟩
  | braces vs => simp [varOk] at h

theorem Inv.extend {ox rx v s} (h : Inv ox rx v s) (s' : State) (new : List Obj) (newR : List Region)
    (hobj : s'.objects = s.objects ++ new) (hreg : s'.regions = s.regions ++ newR) (hptrs : s'.ptrs = s.ptrs)
    (hbl : s'.blocks = s.blocks) (hn : s'.names = s.names)
    (hnew : ∀ ob ∈ new, TyOk ob.ty ∧ ob.region ≠ rx ∧ ob.region < s'.regions.length ∧ ob.replacedBy ≠ some ox)
    (hnewR : ∀ rg ∈ newR, rg.held = []) : Inv ox rx v s' := by
  obtain ⟨⟨ob, hob, h1⟩, hv, ⟨rg, hrg, hrel⟩, hheld, hptr, hty, hap, hin, hblk, hrep, hnm⟩ := h
  have hox : ox < s.objects.length := (List.getElem?_eq_some_iff.mp hob).1
  have hrx : rx < s.regions.length := (List.getElem?_eq_some_iff.mp hrg).1
  have hrx' : s'.regions[rx]? = s.regions[rx]? := by rw [hreg, List.getElem?_append_left hrx]
  refine ⟨⟨ob, by rw [hobj, List.getElem?_append_left hox]; exact hob, h1⟩, ?_, ⟨rg, by rw [hrx']; exact hrg, hrel⟩,
    ?_, by rw [hptrs]; exact hptr, ?_, ?_, ?_, by rw [hbl]; exact hblk, ?_, by rw [hn]; exact hnm⟩
  · simpa [bytesAt, State.region?, hrx'] using hv
  · intro rg' hm
    rw [hreg, List.mem_append] at hm
    rcases hm with hm | hm
    · exact hheld rg' hm
    · rw [hnewR rg' hm]; simp
  · intro ob' hm
    rw [hobj, List.mem_append] at hm
    rcases hm with hm | hm
    · exact hty ob' hm
    · exact (hnew ob' hm).1
  · intro i ob' hi hne
    rw [hobj] at hi
    by_cases hlt : i < s.objects.length
    · rw [List.getElem?_append_left hlt] at hi; exact hap i ob' hi hne
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hi
      exact (hnew ob' (List.mem_of_getElem? hi)).2.1
  · intro ob' hm
    rw [hobj, List.mem_append] at hm
    rcases hm with hm | hm
    · have := hin ob' hm; rw [hreg, List.length_append]; exact Nat.lt_of_lt_of_le this (Nat.le_add_right _ _)
    · exact (hnew ob' hm).2.2.1
  · intro ob' hm
    rw [hobj, List.mem_append] at hm
    rcases hm with hm | hm
    · exact hrep ob' hm
    · exact (hnew ob' hm).2.2.2

theorem Inv.updateObj {ox rx v s} (h : Inv ox rx v s) (o : ObjId) (f : Obj → Obj) (ho : o ≠ ox)
    (hf : ∀ ob, (f ob).ty = ob.ty ∧ (f ob).region = ob.region ∧ (f ob).offset = ob.offset ∧
      (f ob).parent = ob.parent ∧ (f ob).replacedBy ≠ some ox) : Inv ox rx v (s.updateObj o f) := by
  refine h.of ?_ (by simpa [State.updateObj] using h.oxLt) rfl (h.regionsRefl rfl) h.held h.ptrs h.blocks h.names
  intro i ob' hi
  simp only [State.updateObj, List.getElem?_map, List.getElem?_zipIdx] at hi
  cases hs : s.objects[i]? with
  | none => simp [hs] at hi
  | some ob =>
    simp only [hs, Option.map_some, Option.some.injEq, Nat.zero_add] at hi
    subst hi
    refine ⟨ob, rfl, ?_⟩
    by_cases e : i = o
    · subst e
      simp only [beq_self_eq_true, ite_true]
      obtain ⟨a, b, c, d, e⟩ := hf ob
      exact ⟨a, b, c, d, e, fun e' => absurd e' ho⟩
    · simp only [beq_iff_eq, e, ite_false]
      exact ⟨rfl, rfl, rfl, rfl, h.replaced ob (List.mem_of_getElem? hs), fun _ => ⟨rfl, rfl⟩⟩

theorem Inv.linkReplacements {ox rx v s} (h : Inv ox rx v s) (new : ObjId) (hn : new ≠ ox) :
    Inv ox rx v (linkReplacements s new) := by
  unfold Machine.linkReplacements
  generalize s.overlappingWith new = l
  induction l generalizing s with
  | nil => exact h
  | cons o l ih =>
    rw [List.foldl_cons]
    apply ih
    split
    · rename_i hc
      simp only [Bool.and_eq_true, Option.any_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨⟨ob, hob, hend⟩, -⟩, -⟩ := hc
      refine h.updateObj o _ ?_ fun ob => ⟨rfl, rfl, rfl, rfl, fun e => hn (Option.some.inj e)⟩
      rintro rfl
      obtain ⟨ob', hob', hal, -⟩ := h.referent
      simp only [State.obj?] at hob
      rw [hob] at hob'; cases hob'
      rw [hal] at hend; cases hend
    · exact h

theorem varOk_ty {ty : Ty} {init : Object.Init} (h : varOk ty init = true) : ty = cHandle ∨ ty = int := by
  cases init <;> simp_all [varOk] <;> first | exact h | (rcases h with h | h <;> simp [h])

theorem Inv.createObject {ox rx v s1 ty init r s2 o} (h : Inv ox rx v s1) (hv : varOk ty init = true)
    (hfresh : ∀ ob ∈ s1.objects, ob.region ≠ r) (hr : r < s1.regions.length) (hrx : r ≠ rx)
    (hs : createObject M s1 ty r 0 init 1 = .defined (s2, o)) :
    Inv ox rx v s2 ∧ o = s1.objects.length := by
  have hov : ∀ n, s1.objectsOverlapping r 0 n = [] := by
    intro n
    simp only [State.objectsOverlapping, List.map_eq_nil_iff, List.filter_eq_nil_iff, Bool.and_eq_true, beq_iff_eq,
      not_and]
    intro ⟨ob, i⟩ hm he
    exact absurd he (hfresh ob (by rw [(List.mem_zipIdx hm).2.2]; simp))
  unfold Machine.createObject at hs
  split at hs
  · cases hs
  · have hreuse : reuse M s1 ty r 0 = .defined (s1, none) := by
      simp [reuse, reuseConstComplete, reuseState, reuseParent, hov]
    rw [hreuse, bind_def] at hs
    have hu : underConstruction M ty init 1 = false := by
      have c1 : (M.ctorOf? cHandle).isSome = false := by decide
      have c2 : (M.ctorOf? int).isSome = false := by decide
      rcases varOk_ty hv with rfl | rfl <;> simp [underConstruction, c1, c2]
    unfold Machine.createAfter at hs
    simp only [hu, ite_false, Bool.false_eq_true] at hs
    rcases varOk_ty hv with rfl | rfl
    · rw [create_handle] at hs
      have hA := h.extend { s1 with objects := s1.objects ++ [obHandle r, obMember r s1.objects.length] } _ []
        rfl (by simp) rfl rfl rfl (by
        intro ob hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · exact ⟨.inr (.inl rfl), hrx, hr, by simp [obHandle]⟩
        · exact ⟨.inr (.inr rfl), hrx, hr, by simp [obMember]⟩) (by simp)
      have hne : s1.objects.length ≠ ox := fun e => by
        have := h.oxLt; rw [← e] at this; exact Nat.lt_irrefl _ this
      have hL := hA.linkReplacements _ hne
      simp only [bne_self_eq_false, Bool.false_eq_true, ite_false] at hs
      obtain ⟨t, ht, hs⟩ := bind_eq_defined.mp hs
      cases hs
      rcases applyInit_ok _ _ _ _ _ hv with e | ⟨bs, e⟩ <;> rw [e] at ht <;> cases ht
      · exact ⟨hL, rfl⟩
      · exact ⟨hL.writeBytes _ _ _ hrx, rfl⟩
    · rw [create_int] at hs
      have hA := h.extend { s1 with objects := s1.objects ++ [obInt r] } _ [] rfl (by simp) rfl rfl rfl (by
        intro ob hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        subst hm
        exact ⟨.inl rfl, hrx, hr, by simp [obInt]⟩) (by simp)
      have hne : s1.objects.length ≠ ox := fun e => by
        have := h.oxLt; rw [← e] at this; exact Nat.lt_irrefl _ this
      have hL := hA.linkReplacements _ hne
      simp only [bne_self_eq_false, Bool.false_eq_true, ite_false] at hs
      obtain ⟨t, ht, hs⟩ := bind_eq_defined.mp hs
      cases hs
      rcases applyInit_ok _ _ _ _ _ hv with e | ⟨bs, e⟩ <;> rw [e] at ht <;> cases ht
      · exact ⟨hL, rfl⟩
      · exact ⟨hL.writeBytes _ _ _ hrx, rfl⟩

theorem Inv.inBlockName {ox rx v s} (h : Inv ox rx v s) (x : String) (o : ObjId) (ho : o ≠ ox) :
    Inv ox rx v (inBlock (s.setName x o) o) := by
  have h1 : Inv ox rx v (s.setName x o) := by
    refine h.of (ObjLike.refl h rfl) h.oxLt rfl (h.regionsRefl rfl) h.held h.ptrs h.blocks ?_
    intro n o' hm
    simp only [State.setName, List.mem_cons, List.mem_filter, Prod.mk.injEq] at hm
    rcases hm with ⟨-, rfl⟩ | ⟨hm, -⟩
    · exact ho
    · exact h.names n o' hm
  unfold Machine.inBlock
  split
  · rename_i b bs hb
    refine h1.of (ObjLike.refl h1 rfl) h1.oxLt rfl (h1.regionsRefl rfl) h1.held h1.ptrs ?_ h1.names
    intro b' hb'
    simp only [List.mem_cons] at hb'
    rcases hb' with rfl | hb'
    · simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨h1.blocks b (by rw [hb]; exact List.mem_cons_self), fun e => ho e.symm⟩
    · exact h1.blocks b' (by rw [hb]; exact List.mem_cons_of_mem _ hb')
  · exact h1

theorem Inv.var {ox rx v s x ty init indet s'} (h : Inv ox rx v s) (hv : varOk ty init = true)
    (hs : step M s (.var x ty init indet 1) = .defined s') : Inv ox rx v s' := by
  simp only [step] at hs
  split at hs
  · cases hs
  · split at hs
    · cases hs
    · generalize hob : Machine.obtain s _ _ _ = q at hs
      obtain ⟨s1, r⟩ := q
      have hfacts : ∃ rg : Region, rg.held = [] ∧ s1.objects = s.objects ∧ s1.regions = s.regions ++ [rg] ∧
          s1.ptrs = s.ptrs ∧ s1.blocks = s.blocks ∧ s1.names = s.names ∧ r = s.regions.length := by
        simp only [Machine.obtain, Prod.mk.injEq] at hob
        obtain ⟨rfl, rfl⟩ := hob
        exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      obtain ⟨rg, hrg, ho, hreg, hp, hb, hn, rfl⟩ := hfacts
      obtain ⟨⟨s2, o⟩, hc, hs⟩ := bind_eq_defined.mp hs
      cases hs
      have hrx : rx < s.regions.length := by
        obtain ⟨rg, hrg, -⟩ := h.storage; exact (List.getElem?_eq_some_iff.mp hrg).1
      have h1 := h.extend s1 [] [rg] (by simp [ho]) hreg hp hb hn (by simp) (by simp [hrg])
      obtain ⟨h2, rfl⟩ := h1.createObject hv (fun ob hm => Nat.ne_of_lt (h.inRange ob (ho ▸ hm)))
        (by simp [hreg]) (Nat.ne_of_gt hrx) hc
      exact h2.inBlockName x _ (fun e => by have := h.oxLt; rw [← ho, ← e] at this; exact Nat.lt_irrefl _ this)

/-! ## The call of `get` -/

def getDef : FunDef :=
  { name := "get", params := [("w", cHandle)], body := [.member "pp" "w" 0, .loadPtr "q" "pp"], ret := some "q" }

theorem function_get : M.function? "get" = some getDef := by decide

/-- The frame lemma for `int& r = get(&h)`: given that the body keeps
the invariant, the call does. The callee's frame holds only `w`, of the
handle side; its block's end is `endBlockPlain`; and on return the
caller's loans keep pointing to the referent, whose storage is not
released, and `r` gets `q`, a loan. -/
theorem Inv.call {ox rx v s r a s'} (ex : State → Trace → Behavior State) (h : Inv ox rx v s)
    (hex : ∀ t t', Inv ox rx v t → ex t getDef.body = .defined t' → Inv ox rx v t')
    (hr : r ∉ handleNames) (ha : a ∈ handleNames) (hs : call M ex s (some r) "get" [a] [] = .defined s') : Inv ox rx v s' := by
  simp only [Machine.call, function_get] at hs
  simp [getDef] at hs
  obtain ⟨l, hl, hs⟩ := bind_eq_defined.mp hs
  obtain ⟨p, hp, hl⟩ := bind_eq_defined.mp hl
  cases hl
  obtain ⟨t1, ht1, hs⟩ := bind_eq_defined.mp hs
  obtain ⟨t2, ht2, hs⟩ := bind_eq_defined.mp hs
  have hpok := (h.ptr_ok hp).1 ha
  have h1 : Inv ox rx v t1 := by
    refine hex _ _ ?_ ht1
    refine h.of (ObjLike.refl h rfl) h.oxLt rfl (h.regionsRefl rfl) h.held ?_ ?_ (by simp)
    · intro x q hm
      simp only [List.mem_singleton, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      exact ⟨fun _ => hpok, fun hx => absurd (by decide) hx⟩
    · intro b hb
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb
      · simp
      · exact h.blocks b hb
  have h2 : Inv ox rx v t2 := h1.endBlockPlain (by simpa [step] using ht2)
  cases hq : t2.ptr? "q" with
  | none => simp [hq] at hs
  | some pq =>
    simp only [hq] at hs
    cases hs
    have hqok : PtrOk ox "q" pq := h2.ptr_ok (x := "q") (by simp [ptr, hq])
    obtain ⟨rg, hrg, hrel⟩ := h2.storage
    have hla := h2.locAddress_ox
    refine Inv.setPtr ?_ _ _ ⟨fun hr' => absurd hr' hr, fun _ => hqok.2 (by decide)⟩
    refine h2.of (ObjLike.refl h2 rfl) h2.oxLt rfl (h2.regionsRefl rfl) h2.held ?_ h2.blocks h.names
    intro x q hm
    simp only [afterBody, List.mem_map] at hm
    obtain ⟨⟨y, q'⟩, hq', he⟩ := hm
    have hok := h.ptrs y q' hq'
    simp only at he
    split at he
    · rename_i r' off ha'
      split at he
      · cases he
        refine ⟨fun _ => .inr (.inl rfl), fun hy => ?_⟩
        rename_i hrr
        exfalso
        rcases (hok.2 hy).2 with e | e
        · rw [e, hla] at ha'; cases ha'
          simp [State.region?, hrg, hrel] at hrr
        · rw [e] at ha'; simp [State.locAddress] at ha'
      · cases he; exact hok
    · cases he; exact hok

/-! ## Every run -/

theorem allowed_call {x f args refs} (h : allowed (.call x f args refs) = true) :
    ∃ r a, x = some r ∧ f = "get" ∧ args = [a] ∧ refs = [] ∧ r ∉ handleNames ∧ a ∈ handleNames := by
  match x, args, refs, h with
  | some r, [a], [], h =>
    simp [allowed] at h
    exact ⟨r, a, rfl, h.1.1, rfl, rfl, h.1.2, h.2⟩

theorem Inv.beginBlock {ox rx v s s'} (h : Inv ox rx v s) (hs : step M s .beginBlock = .defined s') :
    Inv ox rx v s' := by
  simp only [step, Behavior.defined.injEq] at hs
  subst hs
  refine h.of (ObjLike.refl h rfl) h.oxLt rfl (h.regionsRefl rfl) h.held h.ptrs ?_ h.names
  intro b hb
  simp only [List.mem_cons] at hb
  rcases hb with rfl | hb
  · simp
  · exact h.blocks b hb

theorem contains_iff {x : String} : handleNames.contains x = true ↔ x ∈ handleNames := by simp

/-- Every operation of the grammar that `exec` gives to `step` keeps the
invariant: one frame lemma per operation. -/
theorem Inv.ofStep {ox rx v s op s'} (h : Inv ox rx v s) (hop : allowed op = true)
    (hs : step M s op = .defined s') : Inv ox rx v s' := by
  cases op <;> simp only [allowed, Bool.false_eq_true] at hop
  case var => simp only [Bool.and_eq_true, beq_iff_eq] at hop; obtain ⟨hv, rfl⟩ := hop; exact h.var hv hs
  case addr => exact h.addr (contains_iff.mp hop) hs
  case member => exact h.member (contains_iff.mp hop) hs
  case loadPtr => exact h.loadPtr (by simpa using hop) hs
  case storePtr => exact h.storePtr (by simpa using hop) hs
  case nullPtr =>
    simp only [Bool.or_eq_true, beq_iff_eq] at hop
    exact h.nullPtr (hop.imp_left contains_iff.mp) hs
  case assign => exact h.assign (contains_iff.mp hop) hs
  case read => exact h.read hs
  case call => simp [Machine.step] at hs
  case beginBlock => exact h.beginBlock hs
  case endBlock => exact h.endBlockPlain (by simpa [Machine.step] using hs)

theorem ctorTarget_none {op : Op} (hop : allowed op = true) (t : State) : ctorTarget M t op = none := by
  cases op <;> simp only [allowed, Bool.false_eq_true] at hop <;> try rfl
  simp only [Bool.and_eq_true, beq_iff_eq] at hop
  obtain ⟨hv, rfl⟩ := hop
  have c1 : (M.ctorOf? cHandle).isSome = false := by decide
  have c2 : (M.ctorOf? int).isSome = false := by decide
  rcases varOk_ty hv with rfl | rfl <;> simp [ctorTarget, c1, c2]

/-- The induction: every defined run of a trace of the grammar keeps the
invariant. On the fuel, since a call runs its body with the fuel that
is left. -/
theorem Inv.exec {ox rx v} : ∀ (fuel : Nat) (s : State) (t : Trace) (s' : State), Inv ox rx v s →
    (∀ op ∈ t, allowed op = true) → exec M fuel s t = .defined s' → Inv ox rx v s'
  | 0, _, _, _, _, _, hs => by simp [Machine.exec] at hs
  | _ + 1, s, [], s', h, _, hs => by simp only [Machine.exec, Behavior.defined.injEq] at hs; exact hs ▸ h
  | f + 1, s, op :: ops, s', h, ht, hs => by
    have hop := ht op List.mem_cons_self
    have hops : ∀ op ∈ ops, allowed op = true := fun o ho => ht o (List.mem_cons_of_mem _ ho)
    have h1 := h.tick
    simp only [Machine.exec] at hs
    generalize { s with clock := s.clock + 1 } = s1 at h1 hs
    obtain ⟨s2, hstep, hrest⟩ := bind_eq_defined.mp hs
    refine Inv.exec f s2 ops s' ?_ hops hrest
    clear hs ht hrest
    split at hstep
    · obtain ⟨r, a, rfl, rfl, rfl, rfl, hr, ha⟩ := allowed_call hop
      exact h1.call _ (fun t t' ht he => Inv.exec f t _ t' ht (by decide) he) hr ha hstep
    · simp [allowed] at hop
    · simp [allowed] at hop
    · simp [allowed] at hop
    · rw [h1.blockRunsDtorBody] at hstep
      exact h1.ofStep hop (by simpa using hstep)
    · simp [allowed] at hop
    · obtain ⟨s3, hst, hm⟩ := bind_eq_defined.mp hstep
      rw [ctorTarget_none hop] at hm
      cases hm
      exact h1.ofStep hop hst

/-- In a state that keeps the invariant, a read through a loan that is
not null is defined and reads `v`. -/
theorem Inv.read_loan {ox rx v s r p} (h : Inv ox rx v s) (hr : r ∉ handleNames) (hp : s.ptr? r = some p)
    (hn : p.loc ≠ .null) (y : String) :
    ∃ s', step M s (.read y r) = .defined s' ∧ s'.val? y = some (.int v) := by
  have hok : OkPtr ox p := (h.ptr_ok (x := r) (by simp [ptr, hp])).2 hr
  obtain ⟨hty, hloc | hloc⟩ := hok
  · obtain ⟨ob, hob, hal, hobt, -, -, hreg, hoff⟩ := h.referent
    have ht := h.touch ox
    obtain ⟨ob', hob', -, -, -, -, -, -⟩ := ht.referent
    obtain ⟨ob₀, h0, e1, e2, e3, e4, -, -⟩ := touch_obj? s ox ox ob' hob'
    simp only [State.obj?] at h0
    rw [hob] at h0; cases h0
    have hv := ht.value
    have hsn : scalarName int = "int" := by decide
    have his : integerSize "int" = 4 := by decide
    have hint : int.isIntegral = true := by decide
    have hdec : decode (scalarName int) (bytesAt (s.touch ox) ob'.region ob'.offset
        (integerSize (scalarName int))) = some (.int v) := by
      rw [hsn, his, e3, e4, hreg, hoff]; exact hv
    refine ⟨(s.touch ox).setVal y (.int v), ?_, by simp [State.setVal, State.val?]⟩
    simp only [Machine.step, ptr, hp, bind_def, readThrough, deref, hloc, h.resolve_ox]
    simp only [State.obj?] at hob' ⊢
    rw [hob']
    simp [e1, e2, hal, hobt, hty, hdec, hint, typeAccessible, Model.isScalar]
  · exact absurd hloc hn

/-! ## The statement -/

/-- The run's first two operations reach `start`, whatever follows. -/
theorem run_prefix (t : Trace) (f : Nat) :
    exec M (f + 2) {} (.beginBlock :: (fresh "x" 7 ++ t)) = exec M f start t := rfl

/-- `start` keeps the invariant, with the referent object 0 in region 0. -/
theorem start_inv : Inv 0 0 7 start := by
  refine ⟨⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by decide, ⟨_, rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [start]
  · intro x p hm
    simp only [start, List.mem_singleton, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact ⟨fun h => absurd h (by decide), fun _ => ⟨rfl, .inl rfl⟩⟩
  · simp [start, TyOk]
  · intro i ob hi hne
    match i, hi with
    | 0, _ => exact absurd rfl hne
  · simp [start]
  · simp [start]
  · simp [start]
  · simp [start]

theorem allowedAs_handle {op : Op} (h : allowedAs cHandle op = true) : allowed op = true := by
  cases op <;> simp only [allowedAs] at h <;> try exact h
  split at h
  · rename_i e; simp only [beq_iff_eq] at e; subst e; exact h
  · exact h

/-- The warrant's first fact for the model's handle, over every run of
the grammar: after any trace of `allowed` run from
`int* x = new int(7);`, a loan the state holds that is not null reads 7.
A trace that ends a handle's hold, by `Grammar.destroy`,
`Grammar.assign` or `Grammar.moveFrom`, is one such trace, and
`Grammar.keeps_runs` runs one of each.

The grammar is `allowed`. Out of it: every operation that ends a
lifetime or reuses storage but a block's end, a write through any
pointer, a handle onto an object other than `x`, any call but `get`, and
references. No operation left the grammar because its frame lemma
resisted. -/
theorem handle_outlives_every_run : Outlives (allowedAs cHandle) := by
  intro t ht s hs r p hr hp hn
  unfold run runFrom at hs
  obtain ⟨F, hF⟩ : ∃ F, fuelFor M (.beginBlock :: (fresh "x" 7 ++ t)) = F + 2 := by
    refine ⟨fuelFor M (.beginBlock :: (fresh "x" 7 ++ t)) - 2, ?_⟩
    have : 2 ≤ fuelFor M (.beginBlock :: (fresh "x" 7 ++ t)) := by
      unfold fuelFor
      exact Nat.le_trans (Nat.le_add_left 2 _) (Nat.le_mul_of_pos_right _ (by decide))
    omega
  rw [hF, run_prefix] at hs
  exact (start_inv.exec F start t s (fun op ho => allowedAs_handle (ht op ho)) hs).read_loan hr hp hn "v"

/-- A run of the grammar with `Owner` for `Handle`: make `w` from `x`, read
`r` through its member, and end its block. -/
def ownerRun : Trace :=
  [.beginBlock, .var "w" cOwner .value, .addr "w_" "w", .member "w_p" "w_" 0, .storePtr "w_p" "x",
   .loadPtr "r" "w_p", .endBlock]

/-- The `unique_ptr` shape fails the same statement on `ownerRun`: its
destructor deletes the referent at the block's end, and the loan read
before is then invalid. The statement is not true of every class with
the handle's members and read. -/
theorem owner_fails_some_run : ¬ Outlives (allowedAs cOwner) := by
  intro hall
  have hrun : (match run M (fresh "x" 7 ++ ownerRun) with
      | .defined s => s.ptr? "r"
      | _ => none) = some { ty := int, loc := .invalid } := by
    decide
  cases hr : run M (fresh "x" 7 ++ ownerRun) with
  | defined s =>
    rw [hr] at hrun
    simp only at hrun
    obtain ⟨s', hs', -⟩ := hall ownerRun (by decide) s hr "r" _ (by decide) hrun (by decide)
    have : step M s (.read "v" "r") = .undefined .invalidPointer := by
      simp [Machine.step, ptr, hrun, readThrough, deref]
    rw [this] at hs'; cases hs'
  | _ => rw [hr] at hrun; simp at hrun

/-! ## The grammar in the handle's words -/

namespace Grammar

/-- `Handle h{}; h.p = &x;`, leaving `&h` in `h_` and `&h.p` in `h_p`. -/
def make (h : String) : Trace := holding cHandle h "x"

/-- `Handle d{}; d = s;`: a copy, made as the implicit copy makes it. -/
def copy (d src : String) : Trace :=
  [.var d cHandle .value, .addr (d ++ "_") d, .member (d ++ "_p") (d ++ "_") 0, .assign (d ++ "_") (src ++ "_")]

/-- `d = s;` -/
def assign (d src : String) : Trace := [.assign (d ++ "_") (src ++ "_")]

/-- A move from `h`: its pointer is nulled. -/
def moveFrom (h : String) : Trace := [.nullPtr "n" int, .storePtr (h ++ "_p") "n"]

/-- `int& r = *h;` through the handle's accessor. -/
def readInto (h r : String) : Trace := [.call (some r) "get" [h ++ "_"]]

/-- The end of the innermost block, which destroys the handles made in it. -/
def destroy : Trace := [.endBlock]

/-- An empty handle: `Handle h{};`. -/
def empty (h : String) : Trace := [.var h cHandle .value, .addr (h ++ "_") h]

/-- Every operation of every fragment, for the two handles `w` and `c`
and the loan `r`, is in the grammar. -/
theorem fragments_allowed :
    ∀ h ∈ ["w", "c"], ∀ h' ∈ ["w", "c"], ∀ op ∈ make h ++ copy h h' ++ assign h h' ++ moveFrom h ++
      readInto h "r" ++ destroy ++ empty h, allowedAs cHandle op = true := by decide

/-- A consumer of the grammar for each way a hold ends: make `w`, read `r`
through it, end the hold. Assignment is from an empty handle, since the
grammar's handles hold the referent or nothing. -/
def keeps : Warrant.End → Trace
  | .destroyed => [.beginBlock] ++ make "w" ++ readInto "w" "r" ++ destroy
  | .assigned => make "w" ++ readInto "w" "r" ++ empty "c" ++ assign "w" "c"
  | .movedFrom => make "w" ++ readInto "w" "r" ++ moveFrom "w"

/-- The theorem is not vacuous: each consumer is a trace of the grammar
whose run is defined, and the read after it gives `7`. -/
theorem keeps_runs (e : Warrant.End) :
    (∀ op ∈ keeps e, allowedAs cHandle op = true) ∧
      ((run M (fresh "x" 7 ++ keeps e ++ [.read "v" "r"])).state?.bind (·.val? "v")) = some (.int 7) := by
  cases e <;> decide

end Grammar

end Overload.Lending.EveryRun
