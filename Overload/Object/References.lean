-- Overload/Object/References.lean                                    -*-lean-*-
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Overload.Object.Pointers

/-!
# References as bindings

A reference is a binding of the state: a name, or a holder and a member
name, bound to what a pointer value points to. It is no object
([dcl.ref]/4), so nothing here is a theorem that it has no address or
size: the state has nowhere to keep either
(`decisions.md#reference-representation`). The theorems are about what a
trace can do with one. Every use is a use of the referent, nothing
rebinds it, its lifetime is its block's or its holder's, and it does not
keep its referent alive.

The special cases a run relied on are in `State.specials`
(`decisions.md#reference-special-cases`). A theorem that needs one says
so there.

What the model does not do: a class with a reference member has no
layout entry for it, so its size is that of its other members; `memcpy`
over such an object carries no binding; and a reference binds only
directly, to an object of its own type. The binding that makes a
temporary is the next stage's.
-/

namespace Overload.Object.References

open Machine

def int : Ty := .named "int"
def cRef : Ty := .named "Ref"
def cGive : Ty := .named "Give"
def cMixed : Ty := .named "Mixed"

/-- `struct Ref { int& r; };`
`struct Give { int&& r; };`
`struct Mixed { int n; int& r; };`
`void peek() { int* p = &r; }`, which names a reference it does not
declare. -/
def model : Model :=
  { program :=
      [ .class "Ref", .member cRef { name := "r", ty := .lref int }
      , .class "Give", .member cGive { name := "r", ty := .rref int }
      , .class "Mixed", .member cMixed { name := "n", ty := int }, .member cMixed { name := "r", ty := .lref int } ]
    functions := [ { name := "peek", params := [], body := [.useRef "p" "r"] } ] }

/-- `int x = 1;`, with `&x` in `px`. -/
def x1 : Trace := [.var "x" int (.scalar 1), .addr "px" "x"]

/-- `int* x = new int(7);` -/
def heap : Trace := [.newObject "x" int (.scalar 7)]

/-- The value a run read, by name. -/
def value (b : Behavior State) (v : String) : Option Value := b.state?.bind (·.val? v)

/-- The special cases a run used. -/
def specials (b : Behavior State) : Option (List Special) := b.state?.map (·.specials)

/-! ## A reference is no object -/

/-- `int x = 1; int& r = x; int* p = &r;` makes one object in one region
of storage, and `p` is `&x`: the address of a reference is the address
of its referent, and there is no other address to take. -/
@[std theorem "dcl.ref#4" "dcl.ref#5" "expr.type#1"]
theorem reference_is_no_object :
    (run model (x1 ++ [.ref "r" (.lref int) (.lvalue "px"), .useRef "p" "r"])).state?.map
      (fun s => (s.objects.length, s.regions.length, s.ptr? "p" == s.ptr? "px")) = some (1, 1, true) := by decide

/-- A write through the reference is a write to the referent. -/
@[std theorem "expr.type#1"]
theorem use_is_use_of_referent :
    value (run model (x1 ++ [.ref "r" (.lref int) (.lvalue "px"), .useRef "p" "r", .write "p" 5, .read "v" "px"]))
      "v" = some (.int 5) := by decide

/-- `r = y;` assigns to what `r` refers to. Afterwards `x` has the value
of `y` and `r` still refers to `x`: no operation rebinds a reference. -/
@[std theorem "dcl.init.ref#2"]
theorem assignment_writes_referent :
    (run model (x1 ++ [.var "y" int (.scalar 2), .addr "py" "y", .ref "r" (.lref int) (.lvalue "px"),
      .useRef "p" "r", .assign "p" "py", .read "v" "px", .useRef "q" "r"])).state?.map
      (fun s => (s.val? "v", s.ptr? "q" == s.ptr? "px")) = some (some (.int 2), true) := by decide

/-- A class with a reference member has no layout entry for it. `Mixed`
has the size of its `int`. That is wrong by any implementation and
unobservable by the Standard, which leaves unspecified whether a
reference requires storage. -/
@[std theorem "dcl.ref#4"]
theorem reference_member_has_no_layout :
    model.elements cMixed = [int] ∧ model.sizeOf cMixed = model.sizeOf int := by decide

/-! ## Lifetime -/

/-- A reference declared in a block cannot be named after it. -/
@[std theorem "basic.life#3"]
theorem reference_ends_with_block :
    run model (x1 ++ [.beginBlock, .ref "r" (.lref int) (.lvalue "px"), .endBlock, .useRef "p" "r"]) =
      .illFormed (.unbound "r") := by decide

/-- A reference does not keep its referent alive. After
`int* x = new int(7); int& r = *x; delete x;` the reference refers to
nothing, and a read through it is undefined. -/
@[std theorem "basic.stc.general#4" "basic.compound#6"]
theorem dangling_reference :
    run model (heap ++ [.ref "r" (.lref int) (.lvalue "x"), .delete "x", .useRef "p" "r", .read "v" "p"]) =
      .undefined .invalidPointer := by decide

/-- Nor does a reference member: `Ref h{*x}; delete x;` and a read of
`h.r` is undefined, with `h` alive. -/
@[std theorem "basic.stc.general#4" "basic.compound#6"]
theorem dangling_reference_member :
    run model (heap ++ [.varRefs "h" cRef [("r", .lvalue "x")], .addr "ph" "h", .delete "x",
      .refMember "p" "ph" "r", .read "v" "p"]) = .undefined .invalidPointer := by decide

/-- A reference member's lifetime is its holder's: after `h.~Ref()` the
member cannot be read, though its referent is alive. -/
@[std theorem "basic.stc.general#4" "basic.life#7"]
theorem member_binding_ends_with_holder :
    run model (heap ++ [.varRefs "h" cRef [("r", .lvalue "x")], .addr "ph" "h", .destroy "ph",
      .refMember "p" "ph" "r"]) = .undefined .outsideLifetime := by decide

/-- A reference may be bound to an object outside its lifetime; using it
for the value is what is undefined. -/
@[std theorem "dcl.ref#6" "basic.life#8"]
theorem binds_outside_lifetime :
    (run model (x1 ++ [.destroy "px", .ref "r" (.lref int) (.lvalue "px")])).isDefined = true ∧
    run model (x1 ++ [.destroy "px", .ref "r" (.lref int) (.lvalue "px"), .useRef "p" "r", .read "v" "p"]) =
      .undefined .outsideLifetime := by decide

/-- But not through a null pointer, which designates no object. -/
@[std theorem "dcl.ref#6" "expr.unary.op#1"]
theorem null_reference :
    run model [.nullPtr "n" int, .ref "r" (.lref int) (.lvalue "n")] = .undefined .nullPointer := by decide

/-- A function body cannot name a reference of its caller. -/
theorem callee_cannot_name_callers_reference :
    run model (x1 ++ [.ref "r" (.lref int) (.lvalue "px"), .call none "peek" []]) =
      .illFormed (.unbound "r") := by decide

/-! ## What binds -/

/-- An lvalue reference to non-const binds an lvalue and not an xvalue;
an lvalue reference to const binds either; an rvalue reference binds no
lvalue; and const is not dropped. -/
@[std theorem "dcl.init.ref#5"]
theorem direct_binding :
    run model (x1 ++ [.ref "r" (.lref int) (.xvalue "px")]) = .illFormed .cannotBind ∧
    (run model (x1 ++ [.ref "r" (.lref (.const int)) (.xvalue "px")])).isDefined = true ∧
    (run model (x1 ++ [.ref "r" (.lref (.const int)) (.lvalue "px")])).isDefined = true ∧
    run model (x1 ++ [.ref "r" (.rref int) (.lvalue "px")]) = .illFormed .cannotBind ∧
    run model [.var "x" (.const int) (.scalar 1), .addr "px" "x", .ref "r" (.lref int) (.lvalue "px")] =
      .illFormed .cannotBind := by decide

/-- A reference to const is a view and not a copy: it cannot be written
through, and a write to the object is seen through it. The binding that
is a copy is the one that needed a conversion. -/
@[std theorem "dcl.init.ref#5" "basic.lval#10"]
theorem const_reference_is_a_view :
    run model (x1 ++ [.ref "r" (.lref (.const int)) (.lvalue "px"), .useRef "p" "r", .write "p" 5]) =
      .illFormed .constGlvalue ∧
    value (run model (x1 ++ [.ref "r" (.lref (.const int)) (.lvalue "px"), .write "px" 5, .useRef "p" "r",
      .read "v" "p"])) "v" = some (.int 5) := by decide

/-- A class with a reference member cannot be default-initialized or
value-initialized, and as an aggregate it must have the member
initialized. -/
@[std theorem "class.default.ctor#2" "dcl.init.aggr#6"]
theorem reference_member_must_be_bound :
    run model [.var "h" cRef] = .illFormed .noDefaultConstructor ∧
    run model [.var "h" cRef .value] = .illFormed .noDefaultConstructor ∧
    run model [.varRefs "h" cRef []] = .illFormed .referenceUninitialized ∧
    run model [.var "m" cMixed (.braces [1])] = .illFormed .referenceUninitialized := by decide

/-! ## The special cases -/

/-- A reference member deletes assignment: `a = b;` for two `Ref` is
ill-formed. The language cannot rebind the member and will not assign
through it, so it gives the class no assignment at all. -/
@[std theorem "class.copy.assign#7"]
theorem reference_member_deletes_assignment :
    run model (x1 ++ [.varRefs "a" cRef [("r", .lvalue "px")], .varRefs "b" cRef [("r", .lvalue "px")],
      .addr "pa" "a", .addr "pb" "b", .assign "pa" "pb"]) = .illFormed .notAssignable := by decide

/-- `int&& r = std::move(x); int&& r2 = r;` is ill-formed: `r`, named,
is an lvalue. -/
@[std theorem "expr.prim.id.unqual#12" "dcl.init.ref#5"]
theorem named_rvalue_does_not_bind_rvalue :
    run model (x1 ++ [.ref "r" (.rref int) (.xvalue "px"), .ref "r2" (.rref int) (.name "r")]) =
      .illFormed .cannotBind := by decide

/-- `int& r3 = r;` is well-formed for the same `r`, and the run records
that it relied on the rule. `int&& r2 = std::move(r);` is how the rvalue
is asked for again. -/
@[std theorem "expr.prim.id.unqual#12"]
theorem named_rvalue_binds_lvalue :
    specials (run model (x1 ++ [.ref "r" (.rref int) (.xvalue "px"), .ref "r3" (.lref int) (.name "r")])) =
      some [.namedRvalueIsLvalue] ∧
    (run model (x1 ++ [.ref "r" (.rref int) (.xvalue "px"), .useRef "p" "r",
      .ref "r2" (.rref int) (.xvalue "p")])).isDefined = true := by decide

/-- `Give g{std::move(x)};` and then `std::move(g).r` is an lvalue: it
binds to `int&` and not to `int&&`. The holder was an rvalue and the
read gave nothing. -/
@[std theorem "expr.ref#8"]
theorem rvalue_member_of_rvalue_reads_lvalue :
    specials (run model (x1 ++ [.varRefs "g" cGive [("r", .xvalue "px")], .addr "pg" "g",
      .ref "a" (.lref int) (.member "pg" "r" .xvalue)])) = some [.referenceMemberIsLvalue] ∧
    run model (x1 ++ [.varRefs "g" cGive [("r", .xvalue "px")], .addr "pg" "g",
      .ref "a" (.rref int) (.member "pg" "r" .xvalue)]) = .illFormed .cannotBind := by decide

/-- A reference to a reference collapses: declared `int&& &`, the
reference is an `int&` and binds an lvalue. -/
@[std theorem "dcl.ref#7"]
theorem collapsed_declaration :
    specials (run model (x1 ++ [.ref "r" (.lref (.rref int)) (.lvalue "px")])) = some [.collapsing] := by decide

/-- A run that uses none of the special cases records none. -/
theorem plain_reference_uses_no_special_case :
    specials (run model (x1 ++ [.ref "r" (.lref int) (.lvalue "px"), .useRef "p" "r", .write "p" 5])) =
      some [] := by decide

end Overload.Object.References
