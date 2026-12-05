-- Overload/Object/Destruction.lean                                   -*-lean-*-
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Overload.Object.Machine

/-!
# The period of destruction and destructor bodies

A destructor with a body is a trace run with `this` bound to the object
(`DtorDef`, `Machine.destructWithin`). The object's lifetime ends when
the destructor is invoked ([class.dtor]/18, [basic.life]/2): it is then
in the period of its destruction (`Life.destructing`, [class.cdtor]/1),
its members still within their lifetimes. After the body the members are
destroyed in reverse order of declaration and then the bases, each by
its own destructor ([class.dtor]/13).

What the period makes stateable, each a trace:

* A body may read the object's members: they are destroyed after it.
* A body that destroys a member with a non-trivial destructor leaves it
  to be destroyed a second time, which is undefined, unless it creates
  an object of the member's type in its place.
* A body cannot invoke the destructor again: the lifetime has ended.
* After the destructor finishes, referring to a member is undefined.

`Machine.destroyedBy` is the set of objects whose lifetime a destruction
ends. It is the Standard side's half of the definition of owning, which
is `Overload/Lending/Owning.lean`'s (`decisions.md#owning-definition`).

The order in which the members are destroyed is the rule's and is not a
theorem here: a destructor body sees its own object alone, so no trace
of this fragment observes which of two siblings went first.
-/

namespace Overload.Object.Destruction

open Machine

private def int : Ty := .named "int"
def cM : Ty := .named "M"
def cH : Ty := .named "H"
def cD : Ty := .named "D"
def cS : Ty := .named "S"
def cR : Ty := .named "R"

/-- `struct M { ~M() {} int v; };`
`struct H { ~H() { auto x = m.v; } M m; int n; };`
`struct D { ~D() { m.~M(); } M m; };`
`struct S { ~S() { this->~S(); } int n; };`
`struct R { ~R() { m.~M(); ::new (&m) M; } M m; };` -/
def model : Model :=
  { program :=
      [ .class "M", .special cM { kind := .dtor }, .member cM { name := "v", ty := int }
      , .class "H", .special cH { kind := .dtor }
      , .member cH { name := "m", ty := cM }, .member cH { name := "n", ty := int }
      , .class "D", .special cD { kind := .dtor }, .member cD { name := "m", ty := cM }
      , .class "S", .special cS { kind := .dtor }, .member cS { name := "n", ty := int }
      , .class "R", .special cR { kind := .dtor }, .member cR { name := "m", ty := cM } ]
    dtors :=
      [ { cls := cM }
      , { cls := cH, body := [.member "pm" "this" 0, .member "pv" "pm" 0, .read "x" "pv"] }
      , { cls := cD, body := [.member "pm" "this" 0, .destroy "pm"] }
      , { cls := cS, body := [.destroy "this"] }
      , { cls := cR, body := [.member "pm" "this" 0, .destroy "pm", .placementNew "pn" cM "pm"] } ] }

/-- An object of class `c`, value-initialized, in a block that then
ends. -/
def blockOf (c : Ty) : Trace := [.beginBlock, .var "o" c .value, .endBlock]

/-- An object of class `c`, a pointer to it, and its destructor called. -/
def destroyed (c : Ty) : Trace := [.var "o" c .value, .addr "p" "o", .destroy "p"]

/-! ## The body runs before the members are destroyed -/

/-- `~H() { auto x = m.v; }` reads a member of a member, and the read is
defined: the members are within their lifetimes while the body runs. -/
@[std theorem "class.dtor#13" "class.cdtor#1"]
theorem body_reads_members : (run model (blockOf cH)).isDefined = true := by decide

/-- After the destructor, the object and every subobject of it is
outside its lifetime. -/
@[std theorem "class.dtor#13" "class.dtor#18"]
theorem nothing_survives :
    ((run model (destroyed cH)).state?.map fun s =>
      (s.name? "o").any fun o => (o :: s.subobjectsOf o).all fun x => !s.alive x) = some true := by decide

/-! ## The lifetime ends when the destructor is invoked -/

/-- `~S() { this->~S(); }`: the destructor is invoked for an object whose
lifetime has ended, which is undefined. -/
@[std theorem "class.dtor#18"]
theorem body_cannot_destroy_again : run model (blockOf cS) = .undefined .destructorOutsideLifetime := by decide

/-- A member destroyed by the body is destroyed again after it:
`~D() { m.~M(); }` is undefined. -/
@[std theorem "class.dtor#13" "class.dtor#18"]
theorem member_destroyed_twice : run model (blockOf cD) = .undefined .destructorOutsideLifetime := by decide

/-- Unless an object of the member's type is created in its place before
the body ends: `~R() { m.~M(); ::new (&m) M; }` is defined. -/
@[std theorem "class.dtor#13" "basic.life#10"]
theorem member_recreated_in_body : (run model (blockOf cR)).isDefined = true := by decide

/-- `delete` runs the body too: deleting a `D` is undefined for the same
reason. -/
@[std theorem "expr.delete#5" "class.dtor#18"]
theorem delete_runs_body :
    run model [.newObject "p" cD .value, .delete "p"] = .undefined .destructorOutsideLifetime := by decide

/-! ## After the destructor finishes -/

/-- Referring to a member of an object after its destructor has finished
is undefined. -/
@[std theorem "class.cdtor#1"]
theorem member_after_destructor :
    run model (destroyed cH ++ [.member "pm" "p" 0]) = .undefined .outsideLifetime := by decide

/-- An automatic object destroyed by an explicit call, with nothing
created in its place, is destroyed again at block exit. -/
@[std theorem "basic.life#11"]
theorem explicit_then_block_exit :
    run model (destroyed cH ++ [.endBlock]) = .undefined .implicitDestructor := by decide

/-! ## What a destruction ends -/

/-- Two objects in one block: `H h; M k;`. -/
def two : Trace := [.var "h" cH .value, .var "k" cM .value]

/-- The destruction of `h` ends the lifetime of `h` and of each of its
subobjects, and of nothing else. -/
@[std theorem "class.dtor#13" "basic.life#2"]
theorem destroyed_by_is_the_object_and_its_subobjects :
    ((run model two).state?.map fun s =>
      (s.name? "h").any fun h =>
        (destroyedBy model s h).any fun r =>
          r.all (fun x => x == h || (s.subobjectsOf h).contains x) &&
            (h :: s.subobjectsOf h).all r.contains) = some true := by decide

end Overload.Object.Destruction
