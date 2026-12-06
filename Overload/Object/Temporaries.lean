-- Overload/Object/Temporaries.lean                                   -*-lean-*-
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Overload.Object.References

/-!
# Temporary objects and the references bound to them

A temporary object is destroyed at the end of the full-expression that
made it ([class.temporary]/4), unless a reference binds to it at a site
that extends it ([class.temporary]/6). `Site.fate` is the whole rule:
the declaration of a variable and a braced aggregate extend; a reference
parameter, a parenthesized aggregate and a new-initializer do not; a
mem-initializer, a default member initializer and a return statement
make the binding ill-formed. The declared type of the reference is the
same in all eight.

In the machine a temporary is an object in `State.temps` until
`Op.endFullExpression`. Extension moves it to the innermost block, so
it is destroyed with the block, in reverse order with everything else
there. A reference that outlives a temporary it did not extend refers to
nothing afterwards, and the machine reports the read.

Lifetime extension is recorded in `State.specials`, as the exceptions
are: a theorem here that depends on one says so by that list.

Extension follows the paths of [class.temporary]/6 the model can name:
a subobject, a direct base, and a cast without a user-defined conversion
of a temporary expression; and it recurses through the reference member
of a temporary aggregate. The backing array of an `initializer_list` is
extended as a temporary bound to a reference is ([dcl.init.list]/6). The
range-based `for` extends every temporary of its initializer
([class.temporary]/7), and a structured binding declaration ends the
ones it does not bind ([class.temporary]/10)
(`decisions.md#lifetime-extension-reach`).

What the model does not do: a prvalue of a class whose constructor has a
body, subscripting, `.*`, the conditional and the comma among the paths,
arrays, a temporary aggregate with more than one reference member, and
the expansion statements of [class.temporary]/8 and /9.
-/

namespace Overload.Object.Temporaries

open Machine

def int : Ty := .named "int"
def long : Ty := .named "long"
def cint : Ty := .const int
def cP : Ty := .named "P"
def cS : Ty := .named "S"
def cA : Ty := .named "A"
def cB : Ty := .named "B"
def cC : Ty := .named "C"
def cR : Ty := .named "R"
def cE : Ty := .named "E"
def cD : Ty := .named "D"
def cA3 : Ty := .named "A3"
def cIL : Ty := .named "IL"

/-- `struct P { int a; int b; };`
`struct S { int mi; const P& mp; };`, the class of the Standard's
example under [class.temporary]/6, with `P` for `std::pair<int,int>`.
`struct A { A() : v(42) {} const int& v; };`
`struct B { B() {} const int& v = 42; };`
`struct C { C() : n(5), r(n) {} int n; int& r; };`
`const int* keep(const int& a) { return &a; }`
`const int& pass(const int& a) { return a; }`
`const int& temp() { return 42; }`
`const int& local() { int x = 1; return x; }`
`struct R { const int& m; };`, the `S` of the example in the note to
[class.temporary]/6, renamed since `S` is the paragraph's other example.
`struct E { int e; };` and `struct D : E { int d; };`, a base and a
class derived from it.
`struct A3 { const int e0, e1, e2; };`, the backing array of a list of
three `int`s, and `struct IL { const A3* p; int n; };` the
`initializer_list<int>` onto it.
`const P& passP(const P& a) { return a; }`
`void seeR(const R& a) {}`
`initializer_list<int> list() { return {1, 2, 3}; }`, its result object
given as the pointer parameter `out`. -/
def model : Model :=
  { program :=
      [ .class "P", .member cP { name := "a", ty := int }, .member cP { name := "b", ty := int }
      , .class "S", .member cS { name := "mi", ty := int }, .member cS { name := "mp", ty := .lref (.const cP) }
      , .class "A", .special cA { kind := .defaultCtor, body := .userProvided }
      , .member cA { name := "v", ty := .lref cint }
      , .class "B", .special cB { kind := .defaultCtor, body := .userProvided }
      , .member cB { name := "v", ty := .lref cint, init := true }
      , .class "C", .special cC { kind := .defaultCtor, body := .userProvided }
      , .member cC { name := "n", ty := int }, .member cC { name := "r", ty := .lref int }
      , .class "R", .member cR { name := "m", ty := .lref cint }
      , .class "E", .member cE { name := "e", ty := int }
      , .class "D" [cE], .member cD { name := "d", ty := int }
      , .class "A3", .member cA3 { name := "e0", ty := cint }, .member cA3 { name := "e1", ty := cint }
      , .member cA3 { name := "e2", ty := cint }
      , .class "IL", .member cIL { name := "p", ty := .ptr (.const cA3) }, .member cIL { name := "n", ty := int } ]
    ctors :=
      [ { cls := cA, refInits := [("v", .prvalue int (.scalar 42))] }
      , { cls := cB }
      , { cls := cC, memInits := [(0, .value (.scalar 5))], refInits := [("r", .sub (.lvalue "this") 0)] } ]
    refDefaults := [ (cB, "v", .prvalue int (.scalar 42)) ]
    functions :=
      [ { name := "keep", refParams := [("a", .lref cint)], body := [.useRef "p" "a"], ret := some "p" }
      , { name := "pass", refParams := [("a", .lref cint)], retRef := some (.lref cint, .name "a") }
      , { name := "temp", retRef := some (.lref cint, .prvalue int (.scalar 42)) }
      , { name := "local", body := [.var "x" int (.scalar 1), .addr "px" "x"]
          retRef := some (.lref cint, .lvalue "px") }
      , { name := "passP", refParams := [("a", .lref (.const cP))], retRef := some (.lref (.const cP), .name "a") }
      , { name := "seeR", refParams := [("a", .lref (.const cR))] }
      , { name := "list", params := [("out", cIL)], body := [.returnList "out" cA3 [1, 2, 3]] } ] }

/-- `int x = 1;`, with `&x` in `px`. -/
def x1 : Trace := [.var "x" int (.scalar 1), .addr "px" "x"]

/-- `P{2, 3}`. -/
def pair : RefInit := .prvalue cP (.braces [2, 3])

/-- Read `a.mp.a` for a class `S` object that `p` points to. -/
def readPair (p : String) : Trace := [.refMember "q" p "mp", .member "qa" "q" 0, .read "v" "qa"]

/-- The value a run read, by name. -/
def value (b : Behavior State) (v : String) : Option Value := b.state?.bind (·.val? v)

/-- The special cases a run used. -/
def specials (b : Behavior State) : Option (List Special) := b.state?.map (·.specials)

/-- How many objects are within their lifetimes after a run. -/
def alive (b : Behavior State) : Option Nat := b.state?.map fun s => (s.objects.filter (·.life == .alive)).length

/-! ## The full-expression -/

/-- A temporary object is usable until the end of its full-expression
and not after. -/
@[std theorem "class.temporary#4"]
theorem temporary_ends_with_full_expression :
    value (run model [.temporary "t" int (.scalar 1), .read "v" "t", .endFullExpression]) "v" = some (.int 1) ∧
    run model [.temporary "t" int (.scalar 1), .endFullExpression, .read "v" "t"] =
      .undefined .invalidPointer := by decide

/-! ## Extension -/

/-- `const int& r = 1;` and the temporary is read through `r` after the
full-expression. The run rests on lifetime extension and says so. -/
@[std theorem "class.temporary#6"]
theorem extended_temporary_persists :
    (fun b => (value b "v", specials b))
      (run model [.ref "r" (.lref cint) (.prvalue int (.scalar 1)), .endFullExpression, .useRef "p" "r",
        .read "v" "p"]) = (some (.int 1), some [.lifetimeExtension]) := by decide

/-- The extended temporary lasts as long as the reference and no longer:
it ends with the reference's block. -/
@[std theorem "class.temporary#6" "basic.life#3"]
theorem extended_temporary_ends_with_reference :
    alive (run model [.beginBlock, .ref "r" (.lref cint) (.prvalue int (.scalar 1)), .endFullExpression]) = some 1 ∧
    alive (run model [.beginBlock, .ref "r" (.lref cint) (.prvalue int (.scalar 1)), .endFullExpression,
      .endBlock]) = some 0 := by decide

/-- An rvalue reference extends too, and the temporary can be written
through it. An lvalue reference to non-const does not bind a prvalue at
all. -/
@[std theorem "class.temporary#6" "dcl.init.ref#5"]
theorem rvalue_reference_extends :
    value (run model [.ref "r" (.rref int) (.prvalue int (.scalar 1)), .endFullExpression, .useRef "p" "r",
      .write "p" 5, .read "v" "p"]) "v" = some (.int 5) ∧
    run model [.ref "r" (.lref int) (.prvalue int (.scalar 1))] = .illFormed .cannotBind := by decide

/-- A reference bound to a member of a temporary extends the whole
temporary: `const int& r = P{2, 3}.b;` keeps the `P` and both its
members. -/
@[std theorem "class.temporary#6"]
theorem member_of_temporary_extends_whole :
    (fun b => (value b "v", alive b))
      (run model [.ref "r" (.lref cint) (.sub pair 1), .endFullExpression, .useRef "p" "r", .read "v" "p"]) =
      (some (.int 3), some 3) := by decide

/-- `int i = 1; const long& r = i; i = 2;` and `r` reads 1. The
reference does not refer to its initializer: it refers to a temporary
made by converting it, and that temporary is extended. Two special
cases, and the run names both. Set against `const_reference_is_a_view`,
where the types agree and the same write is seen. -/
@[std theorem "dcl.init.ref#5" "class.temporary#6"]
theorem converted_binding_is_a_copy :
    (fun b => (value b "v", specials b))
      (run model (x1 ++ [.ref "r" (.lref (.const long)) (.converted "px" long), .endFullExpression,
        .write "px" 2, .useRef "p" "r", .read "v" "p"])) =
      (some (.int 1), some [.convertedTemporary, .lifetimeExtension]) ∧
    run model (x1 ++ [.ref "r" (.lref long) (.converted "px" long)]) = .illFormed .cannotBind := by decide

/-- `int&& r = std::move(int{1});` dangles. The temporary went through a
function call, so the reference does not bind to a temporary expression
and nothing extends it. No special case is used and none helps. -/
@[std theorem "class.temporary#6" "class.temporary#4"]
theorem moved_temporary_dangles :
    run model [.temporary "t" int (.scalar 1), .ref "r" (.rref int) (.xvalue "t"), .endFullExpression,
      .useRef "p" "r", .read "v" "p"] = .undefined .invalidPointer := by decide

/-! ## The three exceptions -/

/-- A temporary bound to a reference parameter lasts until the end of
the full-expression containing the call. A pointer the callee kept is
good until then and invalid after. -/
@[std theorem "class.temporary#6" "expr.call#7"]
theorem parameter_binding_does_not_extend :
    (fun b => (value b "v", specials b))
      (run model [.call (some "k") "keep" [] [.prvalue int (.scalar 1)], .read "v" "k", .endFullExpression]) =
      (some (.int 1), some [.parameterException]) ∧
    run model [.call (some "k") "keep" [] [.prvalue int (.scalar 1)], .endFullExpression, .read "v" "k"] =
      .undefined .invalidPointer := by decide

/-- `const int& r = pass(1);` dangles: the temporary was bound to the
parameter, the function returned the parameter, and the reference
declared here binds to an lvalue, not a temporary expression. With an
lvalue argument the same function is harmless. -/
@[std theorem "class.temporary#6"]
theorem passed_through_dangles :
    run model [.call (some "k") "pass" [] [.prvalue int (.scalar 1)], .ref "r" (.lref cint) (.lvalue "k"),
      .endFullExpression, .useRef "p" "r", .read "v" "p"] = .undefined .invalidPointer ∧
    value (run model (x1 ++ [.call (some "k") "pass" [] [.lvalue "px"], .ref "r" (.lref cint) (.lvalue "k"),
      .endFullExpression, .useRef "p" "r", .read "v" "p"])) "v" = some (.int 1) := by decide

/-- The Standard's example. `S a { 1, {2,3} };` extends the temporary
pair to the lifetime of `a`. -/
@[std example "class.temporary#6"]
theorem braced_aggregate_extends :
    (fun b => (value b "v", specials b))
      (run model ([.varRefs "a" cS [("mp", pair)], .endFullExpression, .addr "pa" "a"] ++ readPair "pa")) =
      (some (.int 2), some [.lifetimeExtension]) := by decide

/-- And `S* p = new S{ 1, {2,3} };` creates a dangling reference: the
pair is read within the full-expression and not after it. -/
@[std example "class.temporary#6"]
theorem new_initializer_dangles :
    (fun b => (value b "v", specials b))
      (run model ([.newRefs "p" cS [("mp", pair)]] ++ readPair "p" ++ [.endFullExpression])) =
      (some (.int 2), some [.newInitializerException]) ∧
    run model ([.newRefs "p" cS [("mp", pair)], .endFullExpression] ++ readPair "p") =
      .undefined .invalidPointer := by decide

/-- `S a(1, {2,3});`, with parentheses, dangles as well, where the
braces extended. -/
@[std theorem "class.temporary#6"]
theorem parenthesized_aggregate_dangles :
    run model ([.varRefs "a" cS [("mp", pair)] true, .endFullExpression, .addr "pa" "a"] ++ readPair "pa") =
      .undefined .invalidPointer := by decide

/-! ## The paths and the recursion -/

/-- `R{1}`, `struct R { const int& m; }` with `m` bound to a temporary
`int`. -/
def r1 : RefInit := .aggregate cR "m" (.prvalue int (.scalar 1))

/-- The Standard's example in the note to [class.temporary]/6:
`const S& s = S{1};` and both the `S` and the `int` temporaries have
the lifetime of `s`. The `int` is read through `s.m` after the
full-expression, both end with the block, and the run used lifetime
extension once. Bound to a parameter instead, the aggregate is not
extended, and neither is the `int`: both end with the full-expression. -/
@[std example "class.temporary#6"]
theorem reference_member_extends_recursively :
    (fun b => (value b "v", alive b, specials b))
      (run model [.beginBlock, .ref "s" (.lref (.const cR)) r1, .endFullExpression, .useRef "ps" "s",
        .refMember "q" "ps" "m", .read "v" "q"]) = (some (.int 1), some 2, some [.lifetimeExtension]) ∧
    alive (run model [.beginBlock, .ref "s" (.lref (.const cR)) r1, .endFullExpression, .endBlock]) = some 0 ∧
    alive (run model [.beginBlock, .call none "seeR" [] [r1]]) = some 2 ∧
    alive (run model [.beginBlock, .call none "seeR" [] [r1], .endFullExpression]) = some 0 := by decide

/-- The Standard's example: `const int& b = static_cast<const int&>(0);`
and the temporary `int` has the lifetime of `b`. The cast converts
without a user-defined conversion, so `static_cast<int&>(0)` does not
bind the prvalue at all. -/
@[std example "class.temporary#6"]
theorem cast_extends :
    (fun b => (value b "v", specials b))
      (run model [.ref "b" (.lref cint) (.cast (.prvalue int (.scalar 0)) (.lref cint)), .endFullExpression,
        .useRef "p" "b", .read "v" "p"]) = (some (.int 0), some [.lifetimeExtension]) ∧
    run model [.ref "b" (.lref cint) (.cast (.prvalue int (.scalar 0)) (.lref int))] =
      .illFormed .cannotBind := by decide

/-- `const E& b = D{4, 5};` binds to the base subobject of the
temporary `D`, and extends the whole of it: the `D`, its base and both
members live on. -/
@[std theorem "class.temporary#6"]
theorem base_of_temporary_extends_whole :
    (fun b => (value b "v", alive b, specials b))
      (run model [.ref "b" (.lref (.const cE)) (.base (.prvalue cD (.braces [4, 5])) 0), .endFullExpression,
        .useRef "p" "b", .member "pe" "p" 0, .read "v" "pe"]) = (some (.int 4), some 4, some [.lifetimeExtension]) ∧
    run model [.ref "b" (.lref (.const cE)) (.base (.prvalue cD (.braces [4, 5])) 1)] =
      .illFormed (.unbound "base") := by decide

/-! ## The backing array of an `initializer_list` -/

/-- Read element 1 of the backing array through the `initializer_list`
that `pil` points to. -/
def readList : Trace := [.member "pp" "pil" 0, .loadPtr "q" "pp", .member "e" "q" 1, .read "v" "e"]

/-- `std::initializer_list<int> i3 = { 1, 2, 3 };`, the Standard's
example under [dcl.init.list]/6: the backing array persists for the
lifetime of the variable, and ends with its block. The run used the
rule for the backing array and lifetime extension. Returned from a
function, `return {1, 2, 3};`, the array ends with the return
statement, and the caller's `initializer_list` refers to nothing. -/
@[std theorem "dcl.init.list#6" "stmt.return#5"]
theorem backing_array_extends :
    (fun b => (value b "v", specials b))
      (run model ([.beginBlock, .initList "il" cIL cA3 [1, 2, 3], .endFullExpression, .addr "pil" "il"] ++
        readList)) = (some (.int 2), some [.backingArray, .lifetimeExtension]) ∧
    alive (run model [.beginBlock, .initList "il" cIL cA3 [1, 2, 3], .endFullExpression, .endBlock]) = some 0 ∧
    run model ([.beginBlock, .var "il" cIL, .addr "pil" "il", .call none "list" ["pil"], .endFullExpression] ++
      readList) = .undefined .invalidPointer := by decide

/-! ## The range-based `for` and the structured binding -/

/-- `for (const int& x : pass(1))`, with `pass` returning its reference
parameter: the temporary `int` is bound to the parameter and not to the
range reference, and it lives until the loop ends, which is the end of
the block that is the statement. The same declaration outside a `for`
dangles (`passed_through_dangles`). -/
@[std theorem "class.temporary#7"]
theorem for_range_extends :
    (fun b => (value b "v", specials b))
      (run model [.beginBlock, .call (some "k") "pass" [] [.prvalue int (.scalar 1)],
        .forRange "r" (.lref cint) (.lvalue "k"), .endFullExpression, .useRef "p" "r", .read "v" "p"]) =
      (some (.int 1), some [.parameterException, .forRangeInitializer]) ∧
    alive (run model [.beginBlock, .call (some "k") "passP" [] [pair],
      .forRange "r" (.lref (.const cP)) (.lvalue "k"), .endFullExpression]) = some 3 ∧
    alive (run model [.beginBlock, .call (some "k") "passP" [] [pair],
      .forRange "r" (.lref (.const cP)) (.lvalue "k"), .endFullExpression, .endBlock]) = some 0 := by decide

/-- `const auto& [a, b] = passP(P{2, 3});`: the pair is bound to the
parameter and not to the declaration's reference, so it ends at the end
of the declaration, with no `;` of the trace's own, and `b` refers to
nothing. Bound to the reference, `const auto& [a, b] = P{2, 3};`, it is
extended and `b` reads 3. -/
@[std theorem "class.temporary#10"]
theorem structured_binding_temporaries_end :
    (fun b => (alive b, specials b))
      (run model [.beginBlock, .call (some "k") "passP" [] [pair],
        .structuredBinding "e" (.lref (.const cP)) (.lvalue "k") ["a", "b"]]) =
      (some 0, some [.parameterException, .structuredBindingTemporaries]) ∧
    run model [.beginBlock, .call (some "k") "passP" [] [pair],
      .structuredBinding "e" (.lref (.const cP)) (.lvalue "k") ["a", "b"], .useRef "p" "b", .read "v" "p"] =
      .undefined .invalidPointer ∧
    (fun b => (value b "v", specials b))
      (run model [.beginBlock, .structuredBinding "e" (.lref (.const cP)) pair ["a", "b"], .useRef "p" "b",
        .read "v" "p"]) = (some (.int 3), some [.lifetimeExtension]) := by decide

/-! ## The trait against the machine

`reference_constructs_from_temporary` is a rule on types. Between two
scalar types it says a temporary is bound when a standard conversion
exists and the reference binds a converted initializer. The machine
binds without asking it: it tries the initializer as written, and when
that binding is ill-formed because the types differ, binds the
converted initializer instead, which is the order of the bullets of
[dcl.init.ref]/5. The two are compared on every pairing of the cases
below. -/

/-- The reference types of the scalar cases: `const D&`, `D&` and `D&&`
for `D` among `int`, `long` and `bool`. -/
def scalarTargets : List Ty :=
  [int, long, .named "bool"].flatMap fun d => [.lref (.const d), .lref d, .rref d]

/-- The `U` of the scalar cases: `S`, `S&` and `S&&` for `S` among `int`,
`long` and `bool`, a prvalue, an lvalue and an xvalue. -/
def scalarSources : List Ty :=
  [int, long, .named "bool"].flatMap fun s => [s, .lref s, .rref s]

/-- A source object of type `S` and the pointer `px` to it: a variable
for an lvalue or an xvalue, a temporary of the full-expression for a
prvalue. -/
def scalarSource (u : Ty) : Trace :=
  match u with
  | .lref s | .rref s => [.var "x" s (.scalar 1), .addr "px" "x"]
  | s => [.temporary "px" s (.scalar 1)]

/-- `VAL<U>` as the reference's initializer, as written: `*px`, `std::move(*px)`,
or the prvalue `S{1}`. -/
def scalarInit (u : Ty) : RefInit :=
  match u with
  | .lref _ => .lvalue "px"
  | .rref _ => .xvalue "px"
  | s => .prvalue s (.scalar 1)

/-- The machine's binding of a reference of type `t` to `VAL<U>`: directly to the initializer as written, and, when that is
ill-formed because the reference cannot bind it, to the initializer
converted to the referenced type ([dcl.init.ref]/5). -/
@[std rule "dcl.init.ref#5"]
def bindScalar (t u : Ty) : Behavior State :=
  let bind (pre : Trace) (init : RefInit) : Behavior State :=
    run model (pre ++ [.ref "r" t init, .endFullExpression])
  let direct := match u with
    | .lref _ | .rref _ => bind (scalarSource u) (scalarInit u)
    | _ => bind [] (scalarInit u)
  match direct with
  | .illFormed .cannotBind => bind (scalarSource u) (.converted "px" t.referred.stripConst)
  | b => b

/-- Whether a run bound a temporary and extended it. -/
def extendsTemporary (b : Behavior State) : Bool :=
  (specials b).any (·.contains .lifetimeExtension)

/-- On each scalar case, the trait is true exactly when the machine's
binding makes a temporary and extends it. The trait computes the
conversion from the types; the machine runs the binding, falls back to
the converted initializer when the direct one is ill-formed, and records
the extension it performs. -/
@[std theorem "meta.unary.prop#5" "dcl.init.ref#5" "class.temporary#6"]
theorem trait_matches_machine :
    (scalarTargets.all fun t => scalarSources.all fun u =>
      Program.temporaryProgram.referenceConstructsFromTemporary t u == .ok (extendsTemporary (bindScalar t u))) =
      true := by decide

/-! ## The ill-formed bindings -/

/-- `A() : v(42) {}` for a member `const int& v` is ill-formed. -/
@[std example "class.base.init#8"]
theorem mem_initializer_temporary :
    run model [.var "a" cA] = .illFormed (.bindsTemporary .memInitializerTemporary) := by decide

/-- A constructor that leaves `const int& v = 42;` to its default member
initializer is ill-formed. -/
@[std example "class.base.init#13"]
theorem default_member_initializer_temporary :
    run model [.var "b" cB] = .illFormed (.bindsTemporary .defaultMemberInitializerTemporary) := by decide

/-- A mem-initializer that binds a reference member to another member is
well-formed, and the reference reads that member. -/
@[std theorem "class.base.init#8"]
theorem mem_initializer_to_member :
    value (run model [.var "c" cC, .addr "pc" "c", .refMember "q" "pc" "r", .read "v" "q"]) "v" =
      some (.int 5) := by decide

/-- `return 42;` from a function returning `const int&` is ill-formed.
`return x;` for a local `x` is not: it is well-formed and the result
dangles. The language refuses the one it can see. -/
@[std theorem "stmt.return#6"]
theorem returned_temporary :
    run model [.call (some "k") "temp" []] = .illFormed (.bindsTemporary .returnedTemporary) ∧
    run model [.call (some "k") "local" [], .read "v" "k"] = .undefined .invalidPointer := by decide

end Overload.Object.Temporaries
