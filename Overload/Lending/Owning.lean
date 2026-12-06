-- Overload/Lending/Owning.lean                                       -*-lean-*-
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Overload.Object.Temporaries

/-!
# Owning

The Standard has no term for one object owning another. This is the
definition of `decisions.md#owning-definition`: what an object owns is
what its destructor destroys. `reach m s o` is the set of objects whose
lifetime the destruction of `o` ends, computed by running it
(`Object.Machine.destroyedBy`), and `owns m s o x` is membership.

Owning is said of objects. A wrapper owns an alternative when the
wrapper object owns the object the alternative holds, and a type owns in
the sense that every object of it does. A shared owner's reach depends
on a count; `Overload/Lending/Shared.lean` invents the count as the
owner and makes each `shared_ptr` a handle onto it.

Nothing here is a rule of the Standard, so nothing carries an
`@[std rule]`. The theorems are computations on the traces of
`Overload/Object/Destruction.lean`.

`Owning` has the facts about subobjects: an object owns itself and its
subobjects, and does not own an object beside it. `Held` has the facts
about a pointer an object holds, which are the ones the definition was
wanted for. A class whose destructor deletes through its pointer member
owns the pointee, and a class with the same member and no such
destructor does not. Nothing about the two types' members or reads
tells them apart.
-/

namespace Overload.Lending

open Overload.Object Overload.Object.Machine

/-- The objects the destruction of `o` ends the lifetime of. Empty when
the destruction is not defined. -/
def reach (m : Model) (s : State) (o : ObjId) : List ObjId := (destroyedBy m s o).getD []

/-- `o` owns `x`: destroying `o` ends the lifetime of `x`. -/
def owns (m : Model) (s : State) (o x : ObjId) : Bool := (reach m s o).contains x

namespace Owning

open Destruction

/-- The state after `H h; M k;`, and the two objects. -/
def after : Option (State × ObjId × ObjId) :=
  (run model two).state?.bind fun s =>
    (s.name? "h").bind fun h => (s.name? "k").map fun k => (s, h, k)

/-- An object owns itself. -/
theorem owns_self : (after.map fun (s, h, _) => owns model s h h) = some true := by decide

/-- An object owns its subobjects, to any depth: `h.m`, `h.m.v` and
`h.n`. -/
theorem owns_subobjects :
    (after.map fun (s, h, _) => (s.subobjectsOf h).all (owns model s h)) = some true := by decide

/-- An object does not own an object beside it, nor that object's
subobjects. -/
theorem does_not_own_sibling :
    (after.map fun (s, h, k) => (k :: s.subobjectsOf k).any (owns model s h)) = some false := by decide

/-- Owning is not symmetric: a member does not own the object it is a
member of. -/
theorem member_does_not_own_holder :
    (after.map fun (s, h, _) => (s.subobjectsOf h).any fun x => owns model s x h) = some false := by decide

/-- An object whose lifetime has ended owns nothing: after `h` is
destroyed, its reach is empty. -/
theorem ended_owns_nothing :
    ((run model (destroyed cH)).state?.bind fun s => (s.name? "o").map fun o => reach model s o) = some [] := by
  decide

end Owning

/-! ## A pointer an object holds -/

namespace Held

open Pointers

/-- The state after `int* x = new int(7);` and an object `w` of class `c`
holding `x`, with the object `w` and the `int`. -/
def holds (c : Ty) : Option (State × ObjId × ObjId) :=
  (run model (fresh "x" 7 ++ holding c "w" "x")).state?.bind fun s =>
    (s.name? "w").bind fun w =>
      (s.ptr? "x").bind fun p => match p.loc with | .object x => some (s, w, x) | _ => none

/-- The same, with the holder a member of an enclosing object: `c` is
`Outer` or `Holder`, whose first member's first member is the pointer. -/
def holdsWithin (c : Ty) : Option (State × ObjId × ObjId) :=
  (run model (fresh "x" 7 ++
    [.var "w" c .value, .addr "w_" "w", .member "w_m" "w_" 0, .member "w_p" "w_m" 0, .storePtr "w_p" "x"])).state?.bind
    fun s => (s.name? "w").bind fun w =>
      (s.ptr? "x").bind fun p => match p.loc with | .object x => some (s, w, x) | _ => none

/-- A class whose destructor deletes through its pointer member owns the
pointee: the `unique_ptr` shape. -/
theorem owns_through_pointer : ((holds cOwner).map fun (s, w, x) => owns model s w x) = some true := by decide

/-- A class with a pointer member and no destructor of its own does not
own the pointee: the handle. -/
theorem handle_does_not_own : ((holds cHandle).map fun (s, w, x) => owns model s w x) = some false := by decide

/-- The two classes have the same members, name for name and type for
type, and the same size. They differ in owning, and so owning is not a
function of what a type holds or of how it is read. It is in the
destructor's body. -/
theorem same_members_different_owning :
    model.membersOf cOwner = model.membersOf cHandle ∧ model.sizeOf cOwner = model.sizeOf cHandle ∧
    ((holds cOwner).map fun (s, w, x) => owns model s w x) ≠
      ((holds cHandle).map fun (s, w, x) => owns model s w x) := by decide

/-- Owning is transitive through a member that owns: `Outer`, which
declares no destructor, owns what its `Owner` member owns. -/
theorem ownership_transitive : ((holdsWithin cWrap).map fun (s, w, x) => owns model s w x) = some true := by decide

/-- A handle cuts the chain: `Holder` owns its `Handle` member and not
what the handle points to. -/
theorem loan_cuts_ownership :
    ((holdsWithin cHolder).map fun (s, w, x) =>
      (s.subobjectsOf w).all (owns model s w) && !owns model s w x) = some true := by decide

/-- The state after `Owner a` holding `x`, `Owner b`, and `give(&b, &a)`,
with `a`, `b` and the `int`. -/
def given : Option (State × ObjId × ObjId × ObjId) :=
  (run model (fresh "x" 7 ++ holding cOwner "a" "x" ++
    [.var "b" cOwner .value, .addr "b_" "b", .call none "give" ["b_", "a_"]])).state?.bind fun s =>
    (s.name? "a").bind fun a => (s.name? "b").bind fun b =>
      (s.ptr? "x").bind fun p => match p.loc with | .object x => some (s, a, b, x) | _ => none

/-- After a give the giver is still within its lifetime, still owns
itself, and will still be destroyed by whatever owned it. What it gave
is the receiver's: the receiver owns the pointee and the giver does not. -/
theorem give_keeps_owner :
    (given.map fun (s, a, b, x) =>
      s.alive a && owns model s a a && !owns model s a x && owns model s b x) = some true := by decide

/-- A copy is not a give: after the implicit copy of an `Owner`, both
objects own the pointee, which is one owner too many. -/
theorem copy_makes_two_owners :
    ((run model (fresh "x" 7 ++ holding cOwner "a" "x" ++
      [.var "b" cOwner .value, .addr "b_" "b", .assign "b_" "a_"])).state?.bind fun s =>
      (s.name? "a").bind fun a => (s.name? "b").bind fun b =>
        (s.ptr? "x").bind fun p => match p.loc with
          | .object x => some (owns model s a x && owns model s b x)
          | _ => none) = some true := by decide

end Held

/-! ## A reference an object holds -/

namespace Referred

open References

/-- The state after `int* x = new int(7); Ref w{*x};`, with the object
`w` and the `int`. -/
def refers : Option (State × ObjId × ObjId) :=
  (run model (heap ++ [.varRefs "w" cRef [("r", .lvalue "x")]])).state?.bind fun s =>
    (s.name? "w").bind fun w =>
      (s.ptr? "x").bind fun p => match p.loc with | .object x => some (s, w, x) | _ => none

/-- A class with a reference member does not own what the member refers
to. Its reach is itself alone: the reference is no object, so there is
not even a member there to own. -/
theorem reference_member_does_not_own :
    (refers.map fun (s, w, x) => (owns model s w x, reach model s w == [w])) = some (false, true) := by decide

/-- The referent outlives the holder: after the holder's block ends the
`int` is still read. -/
theorem referent_outlives_holder :
    ((run model (heap ++ [.beginBlock, .varRefs "w" cRef [("r", .lvalue "x")], .endBlock,
      .read "v" "x"])).state?.bind (·.val? "v")) = some (.int 7) := by decide

/-- The literal reference and the rebinding one. `Ref { int& r; }` and
`Handle { int* p; }` both refer and neither owns. They differ in
assignment: the handle's is defined and rebinds it, and the reference's
is deleted. That is why a type that lends and can be assigned holds a
pointer. -/
theorem reference_and_handle_differ_in_assignment :
    (refers.map fun (s, w, x) => owns model s w x) = (Held.holds Pointers.cHandle).map (fun (s, w, x) =>
      owns Pointers.model s w x) ∧
    run model (heap ++ [.varRefs "a" cRef [("r", .lvalue "x")], .varRefs "b" cRef [("r", .lvalue "x")],
      .addr "pa" "a", .addr "pb" "b", .assign "pa" "pb"]) = .illFormed .notAssignable ∧
    (run Pointers.model (Pointers.fresh "x" 7 ++ Pointers.holding Pointers.cHandle "a" "x" ++
      Pointers.holding Pointers.cHandle "b" "x" ++ [.assign "a_" "b_"])).isDefined = true := by decide

end Referred

/-! ## A reference that extends a temporary -/

namespace Extended

open Temporaries

/-- The objects whose lifetime an operation ends: those alive after the
trace and not after the trace and the operation. A reference is no
object and has no `reach`; what its end destroys is read off the run. -/
def endedBy (m : Model) (t : Trace) (op : Op) : Option (List ObjId) :=
  (run m t).state?.bind fun s => (run m (t ++ [op])).state?.map fun s' =>
    (List.range s.objects.length).filter fun o => s.alive o && !s'.alive o

/-- `{ const int& r = 1; }`: the end of the reference destroys the
temporary. Under the definition of owning, a destructor's reach, this
reference owns. -/
theorem extended_reference_owns :
    endedBy model [.beginBlock, .ref "r" (.lref cint) (.prvalue int (.scalar 1)), .endFullExpression] .endBlock =
      some [0] := by decide

/-- `{ const int& r = x; }`: the end of the reference destroys nothing.
The declared type is the one above. Whether a reference owns is not in
its type and not in its declaration: it is in the value category of its
initializer. -/
theorem lvalue_reference_does_not_own :
    endedBy model (x1 ++ [.beginBlock, .ref "r" (.lref cint) (.lvalue "px"), .endFullExpression]) .endBlock =
      some [] := by decide

/-- A reference parameter of the same type, bound to a temporary, does
not own it either: the call's end destroys nothing, and the
full-expression's does. -/
theorem parameter_reference_does_not_own :
    endedBy model [.call (some "k") "keep" [] [.prvalue int (.scalar 1)]] .endFullExpression = some [0] ∧
    (run model [.call (some "k") "keep" [] [.prvalue int (.scalar 1)]]).state?.map
      (fun s => (s.objects.filter (·.life == .alive)).length) = some 1 := by decide

end Extended

end Overload.Lending
