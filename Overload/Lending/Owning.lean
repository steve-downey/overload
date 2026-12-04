-- Overload/Lending/Owning.lean                                       -*-lean-*-
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Overload.Object.Destruction

/-!
# Owning

The Standard has no term for one object owning another. This is the
definition of `decisions.md#owning-definition`: what an object owns is
what its destructor destroys. `reach m s o` is the set of objects whose
lifetime the destruction of `o` ends, computed by running it
(`Object.Machine.destroyedBy`), and `owns m s o x` is membership.

Owning is said of objects. A wrapper owns an alternative when the
wrapper object owns the object the alternative holds, and a type owns in
the sense that every object of it does. Shared owners, whose reach
depends on a count, are out of the fragment.

Nothing here is a rule of the Standard, so nothing carries an
`@[std rule]`. The theorems are computations on the traces of
`Overload/Object/Destruction.lean`.

What this stage can say: an object owns itself and its subobjects, and
does not own an object beside it. That an object owns what its
destructor body destroys through a pointer it holds, and that a handle
does not own its referent, wait for pointers held by objects
(`decisions.md#pointer-members`).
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

end Overload.Lending
