-- Overload/Object/ReferenceEmit.lean                                 -*-lean-*-
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Overload.Object.Temporaries
import Overload.Object.Emit

/-!
# Differential cases for references, temporaries and the trait

Constant evaluation is the oracle, as for the object model's cases in
`Overload/Object/Emit.lean`: a `static_assert` on a `constexpr` function
that runs a trace is well-formed exactly when the machine gives the
trace defined behaviour ([expr.const.core]/2). A dangling read is
undefined behaviour, which constant evaluation must diagnose, so a trace
that reads through a reference or pointer to a temporary that has ended
is a case expected to be rejected; a binding the machine refuses as
ill-formed is a case expected to be rejected by the compiler before any
evaluation.

Each case pairs a trace of `References.model` or `Temporaries.model`
with the C++ that spells it. Both the expectation and the value the
`static_assert` compares with are computed from the run: the value is
what the trace read into its result name. `OverloadTest/Emit.lean`
checks both against the machine.

The trait's cases are `static_assert`s on
`__reference_constructs_from_temporary(T, U)`, the builtin both GCC and
Clang provide, compared with what `Program.referenceConstructsFromTemporary`
computes over `Program.temporaryProgram`; a pair the model leaves to the
oracle (`.soft`) is not emitted.

The special cases of `Overload/Object/Reference.lean` added on 28
December 2026 have cases stated by hand, since the model lists them as
rules and does not compute them: each case asserts what its constructor
says, and a contrast with a pointer where the language parts the two.
Two of them test less than their rule.

- `special_undefined_binding_null`: constant evaluation refuses the
  indirection through the null pointer before the binding, so the case
  cannot tell [dcl.ref]/6 from the rule on indirection.
- `special_member_trivially_copyable`: the rebinding by `memcpy` cannot
  run in constant evaluation, and `std::bit_cast` of a class with a
  reference member is not a constant expression ([bit.cast]/3), so the
  case asserts only the traits.
- `expansionStatementTemporaries` has no case: expansion statements are
  C++26 and the harness compiles with `-std=c++23`.

What constant evaluation cannot run, or the C++ cannot spell, stays out.

- `reference_is_no_object` and `reference_member_has_no_layout`: the
  address and size of a reference are what the state has nowhere to
  keep, and nothing a constant expression can read separates the model
  from an implementation.
- `callee_cannot_name_callers_reference` is name lookup, not a rule of
  references.
- The extension of a temporary bound to `seeR`'s parameter, and its end
  at the full-expression: a function with a `void` result gives the
  caller no pointer through which to read after it.
- The `int` form of `for_range_extends`: `pass(1)` is not a range. The
  case uses `passP` on `P`, given `begin` and `end` in the C++, which do
  not change its object representation.
- `base_of_temporary_extends_whole`'s second half binds through an index
  that is not a base, which has no C++ spelling.
- `return 42;` from a function returning `const int&` is ill-formed by
  [stmt.return]/6, which is P2748R5 and C++26; the harness compiles with
  `-std=c++23`, where the compilers warn. The case calls the function and
  reads the result, which constant evaluation rejects in either
  language, so the case tests the dangling read and not the rule.
-/

namespace Overload.Object.ReferenceEmit

open Overload.Emit Overload.Object.Machine
open Overload.Object.Emit (ObjectCase constant)

private def cite (s : String) : Overload.Std.Citation :=
  match Overload.Std.parseCitation s with
  | .ok c => c
  | .error _ => default

/-- The value the trace read into `v`, if the run was defined and read
an `int` there; 0 otherwise. -/
def resultOf (m : Model) (t : Trace) (v : Option String) : Int :=
  match v, run m t with
  | some v, .defined s =>
    match s.val? v with
    | some (.int n) => n
    | _ => 0
  | _, _ => 0

/-- A case: the trace, the declarations its C++ needs beyond `prelude`,
and a `constexpr` function body that spells the trace and returns the
value the trace reads into `result`, or 0 when it reads none. The
expectation and the value are the machine's. -/
def mk (prelude : String) (m : Model) (name cite' : String) (trace : Trace) (body : String)
    (result : Option String := some "v") (extra : String := "") : ObjectCase :=
  let expected := resultOf m trace result
  let cpp := prelude ++ extra ++ s!"constexpr int f() \{\n{body}}\n" ++
    (if constant m trace then s!"static_assert(f() == {expected});\n"
     else s!"// the model expects the evaluation not to be a constant expression\nstatic_assert(f() == {expected});\n")
  { case :=
      { name, cite := cite cite', program := [], query := .raw cpp (constant m trace)
        source := "computed by Overload.Object.Machine.run; constant evaluation is the oracle"
        prelude := "" }
    trace, model := m }

/-! ## References (`Overload/Object/References.lean`) -/

private def int : Ty := References.int
private def cint : Ty := .const int
private def cRef : Ty := References.cRef
private def cGive : Ty := References.cGive
private def cMixed : Ty := References.cMixed

/-- The classes of `References.model`. -/
def referenceClasses : String :=
  "#include <memory>\n" ++
  "struct Ref { int& r; };\nstruct Give { int&& r; };\nstruct Mixed { int n; int& r; };\n"

private def r (name cite : String) (trace : Trace) (body : String) (result : Option String := some "v") :
    ObjectCase :=
  mk referenceClasses References.model name cite trace body result

private def x1 : Trace := References.x1
private def heap : Trace := References.heap

/-- An `int` in allocated storage whose lifetime has ended, which is
how the binding to an object outside its lifetime is spelled: an `int`
variable destroyed with `std::destroy_at` is destroyed again when its
block exits, which both constant evaluators reject
(`Object.Emit.scalarDestroyedAtBlockExit`). -/
private def dead : Trace := [.malloc "s" 4, .placementNew "x" int "s" (.scalar 1), .destroy "x"]

private def deadText : String :=
  "  std::allocator<int> al;\n  int* s = al.allocate(1);\n  int* x = std::construct_at(s, 1);\n" ++
  "  std::destroy_at(x);\n"

/-- The reference cases. -/
def referenceCases : List ObjectCase :=
  [ r "reference_use_is_use_of_referent" "expr.type#1"
      (x1 ++ [.ref "r" (.lref int) (.lvalue "px"), .useRef "p" "r", .write "p" 5, .read "v" "px"])
      "  int x = 1;\n  int& r = x;\n  int* p = &r;\n  *p = 5;\n  return x;\n"
  , r "reference_assignment_writes_referent" "dcl.init.ref#2"
      (x1 ++ [.var "y" int (.scalar 2), .addr "py" "y", .ref "r" (.lref int) (.lvalue "px"), .useRef "p" "r",
        .assign "p" "py", .read "v" "px"])
      "  int x = 1;\n  int y = 2;\n  int& r = x;\n  r = y;\n  return x;\n"
  , r "reference_ends_with_block" "basic.life#3"
      (x1 ++ [.beginBlock, .ref "r" (.lref int) (.lvalue "px"), .endBlock, .useRef "p" "r"])
      "  int x = 1;\n  {\n    int& r = x;\n  }\n  int* p = &r;\n  return 0;\n" none
  , r "reference_dangling" "basic.stc.general#4"
      (heap ++ [.ref "r" (.lref int) (.lvalue "x"), .delete "x", .useRef "p" "r", .read "v" "p"])
      "  int* x = new int(7);\n  int& r = *x;\n  delete x;\n  return r;\n"
  , r "reference_member_dangling" "basic.stc.general#4"
      (heap ++ [.varRefs "h" cRef [("r", .lvalue "x")], .addr "ph" "h", .delete "x", .refMember "p" "ph" "r",
        .read "v" "p"])
      "  int* x = new int(7);\n  Ref h{*x};\n  delete x;\n  return h.r;\n"
  , r "reference_member_ends_with_holder" "basic.life#7"
      (x1 ++ [.varRefs "h" cRef [("r", .lvalue "px")], .addr "ph" "h", .destroy "ph", .refMember "p" "ph" "r",
        .read "v" "p"])
      "  int x = 1;\n  Ref h{x};\n  std::destroy_at(&h);\n  return h.r;\n"
  , r "reference_binds_outside_lifetime" "dcl.ref#6"
      (dead ++ [.ref "r" (.lref int) (.lvalue "x"), .free "s"])
      (deadText ++ "  int& r = *x;\n  (void)r;\n  al.deallocate(s, 1);\n  return 0;\n") none
  , r "reference_read_outside_lifetime" "basic.life#8"
      (dead ++ [.ref "r" (.lref int) (.lvalue "x"), .useRef "p" "r", .read "v" "p", .free "s"])
      (deadText ++ "  int& r = *x;\n  const int v = r;\n  al.deallocate(s, 1);\n  return v;\n")
  , r "reference_null" "dcl.ref#6"
      [.nullPtr "n" int, .ref "r" (.lref int) (.lvalue "n")]
      "  int* n = nullptr;\n  int& r = *n;\n  (void)r;\n  return 0;\n" none
  , r "reference_lvalue_binds_no_xvalue" "dcl.init.ref#5"
      (x1 ++ [.ref "r" (.lref int) (.xvalue "px")])
      "  int x = 1;\n  int& r = std::move(x);\n  (void)r;\n  return 0;\n" none
  , r "reference_const_binds_xvalue" "dcl.init.ref#5"
      (x1 ++ [.ref "r" (.lref cint) (.xvalue "px"), .useRef "p" "r", .read "v" "p"])
      "  int x = 1;\n  const int& r = std::move(x);\n  return r;\n"
  , r "reference_rvalue_binds_no_lvalue" "dcl.init.ref#5"
      (x1 ++ [.ref "r" (.rref int) (.lvalue "px")])
      "  int x = 1;\n  int&& r = x;\n  (void)r;\n  return 0;\n" none
  , r "reference_const_not_dropped" "dcl.init.ref#5"
      [.var "x" cint (.scalar 1), .addr "px" "x", .ref "r" (.lref int) (.lvalue "px")]
      "  const int x = 1;\n  int& r = x;\n  (void)r;\n  return 0;\n" none
  , r "reference_const_write_refused" "basic.lval#10"
      (x1 ++ [.ref "r" (.lref cint) (.lvalue "px"), .useRef "p" "r", .write "p" 5])
      "  int x = 1;\n  const int& r = x;\n  r = 5;\n  return 0;\n" none
  , r "reference_const_is_a_view" "dcl.init.ref#5"
      (x1 ++ [.ref "r" (.lref cint) (.lvalue "px"), .write "px" 5, .useRef "p" "r", .read "v" "p"])
      "  int x = 1;\n  const int& r = x;\n  x = 5;\n  return r;\n"
  , r "reference_member_no_default_init" "class.default.ctor#2"
      [.var "h" cRef]
      "  Ref h;\n  (void)h;\n  return 0;\n" none
  , r "reference_member_empty_braces" "dcl.init.aggr#6"
      [.varRefs "h" cRef []]
      "  Ref h{};\n  (void)h;\n  return 0;\n" none
  , r "reference_member_not_initialized" "dcl.init.aggr#6"
      [.var "m" cMixed (.braces [1])]
      "  Mixed m{1};\n  (void)m;\n  return 0;\n" none
  , r "reference_member_deletes_assignment" "class.copy.assign#7"
      (x1 ++ [.varRefs "a" cRef [("r", .lvalue "px")], .varRefs "b" cRef [("r", .lvalue "px")], .addr "pa" "a",
        .addr "pb" "b", .assign "pa" "pb"])
      "  int x = 1;\n  Ref a{x};\n  Ref b{x};\n  a = b;\n  return 0;\n" none
  , r "reference_named_rvalue_binds_no_rvalue" "expr.prim.id.unqual#12"
      (x1 ++ [.ref "r" (.rref int) (.xvalue "px"), .ref "r2" (.rref int) (.name "r")])
      "  int x = 1;\n  int&& r = std::move(x);\n  int&& r2 = r;\n  (void)r2;\n  return 0;\n" none
  , r "reference_named_rvalue_binds_lvalue" "expr.prim.id.unqual#12"
      (x1 ++ [.ref "r" (.rref int) (.xvalue "px"), .ref "r3" (.lref int) (.name "r"), .useRef "p" "r3",
        .read "v" "p"])
      "  int x = 1;\n  int&& r = std::move(x);\n  int& r3 = r;\n  return r3;\n"
  , r "reference_named_rvalue_moved_again" "expr.prim.id.unqual#12"
      (x1 ++ [.ref "r" (.rref int) (.xvalue "px"), .useRef "p" "r", .ref "r2" (.rref int) (.xvalue "p"),
        .useRef "q" "r2", .read "v" "q"])
      "  int x = 1;\n  int&& r = std::move(x);\n  int&& r2 = std::move(r);\n  return r2;\n"
  , r "reference_member_of_rvalue_binds_lvalue" "expr.ref#8"
      (x1 ++ [.varRefs "g" cGive [("r", .xvalue "px")], .addr "pg" "g",
        .ref "a" (.lref int) (.member "pg" "r" .xvalue), .useRef "p" "a", .read "v" "p"])
      "  int x = 1;\n  Give g{std::move(x)};\n  int& a = std::move(g).r;\n  return a;\n"
  , r "reference_member_of_rvalue_binds_no_rvalue" "expr.ref#8"
      (x1 ++ [.varRefs "g" cGive [("r", .xvalue "px")], .addr "pg" "g",
        .ref "a" (.rref int) (.member "pg" "r" .xvalue)])
      "  int x = 1;\n  Give g{std::move(x)};\n  int&& a = std::move(g).r;\n  (void)a;\n  return 0;\n" none
  , r "reference_collapsed" "dcl.ref#7"
      (x1 ++ [.ref "r" (.lref (.rref int)) (.lvalue "px"), .useRef "p" "r", .read "v" "p"])
      "  int x = 1;\n  using RR = int&&;\n  RR& r = x;\n  return r;\n" ]

/-! ## Temporaries and lifetime extension (`Overload/Object/Temporaries.lean`) -/

private def long : Ty := Temporaries.long
private def cP : Ty := Temporaries.cP
private def cS : Ty := Temporaries.cS
private def cA : Ty := Temporaries.cA
private def cB : Ty := Temporaries.cB
private def cC : Ty := Temporaries.cC
private def cR : Ty := Temporaries.cR
private def cE : Ty := Temporaries.cE
private def cD : Ty := Temporaries.cD
private def cA3 : Ty := Temporaries.cA3
private def cIL : Ty := Temporaries.cIL
private def pair : RefInit := Temporaries.pair

/-- The classes and functions of `Temporaries.model` that are
well-formed to declare. `P` has `begin` and `end` so that a range-based
`for` can iterate it; they read `a` and change nothing of its object
representation. `std::initializer_list<int>` stands for `IL` and its
backing array for `A3`. `A`, `B`, `temp`, `local` and `list` are
declared only by the case that uses them, since `A` and `B` are
ill-formed. -/
def temporaryClasses : String :=
  "#include <initializer_list>\n#include <memory>\n" ++
  "struct P {\n  int a;\n  int b;\n" ++
  "  constexpr const int* begin() const { return &a; }\n" ++
  "  constexpr const int* end() const { return &a + 1; }\n};\n" ++
  "struct S { int mi; const P& mp; };\n" ++
  "struct C { constexpr C() : n(5), r(n) {} int n; int& r; };\n" ++
  "struct R { const int& m; };\n" ++
  "struct E { int e; };\nstruct D : E { int d; };\n" ++
  "constexpr const int* keep(const int& a) { return &a; }\n" ++
  "constexpr const int& pass(const int& a) { return a; }\n" ++
  "constexpr const P& passP(const P& a) { return a; }\n"

private def t (name cite : String) (trace : Trace) (body : String) (result : Option String := some "v")
    (extra : String := "") : ObjectCase :=
  mk temporaryClasses Temporaries.model name cite trace body result extra

private def readPair (p : String) : Trace := Temporaries.readPair p
private def readList : Trace := Temporaries.readList
private def r1 : RefInit := Temporaries.r1
private def one : RefInit := .prvalue int (.scalar 1)

/-- The temporary cases. -/
def temporaryCases : List ObjectCase :=
  [ t "temporary_extended_persists" "class.temporary#6"
      [.ref "r" (.lref cint) one, .endFullExpression, .useRef "p" "r", .read "v" "p"]
      "  const int& r = 1;\n  return r;\n"
  , t "temporary_extended_ends_with_block" "class.temporary#6"
      [.beginBlock, .ref "r" (.lref cint) one, .endFullExpression, .useRef "p" "r", .endBlock, .read "v" "p"]
      "  const int* p;\n  {\n    const int& r = 1;\n    p = &r;\n  }\n  return *p;\n"
  , t "temporary_rvalue_reference_extends" "class.temporary#6"
      [.ref "r" (.rref int) one, .endFullExpression, .useRef "p" "r", .write "p" 5, .read "v" "p"]
      "  int&& r = 1;\n  r = 5;\n  return r;\n"
  , t "temporary_lvalue_reference_binds_no_prvalue" "dcl.init.ref#5"
      [.ref "r" (.lref int) one]
      "  int& r = 1;\n  (void)r;\n  return 0;\n" none
  , t "temporary_member_extends_whole" "class.temporary#6"
      [.ref "r" (.lref cint) (.sub pair 1), .endFullExpression, .useRef "p" "r", .read "v" "p"]
      "  const int& r = P{2, 3}.b;\n  return r;\n"
  , t "temporary_converted_binding_is_a_copy" "dcl.init.ref#5"
      (x1 ++ [.ref "r" (.lref (.const long)) (.converted "px" long), .endFullExpression, .write "px" 2,
        .useRef "p" "r", .read "v" "p"])
      "  int x = 1;\n  const long& r = x;\n  x = 2;\n  return r;\n"
  , t "temporary_converted_binds_no_lvalue_reference" "dcl.init.ref#5"
      (x1 ++ [.ref "r" (.lref long) (.converted "px" long)])
      "  int x = 1;\n  long& r = x;\n  (void)r;\n  return 0;\n" none
  , t "temporary_moved_dangles" "class.temporary#4"
      [.temporary "t" int (.scalar 1), .ref "r" (.rref int) (.xvalue "t"), .endFullExpression, .useRef "p" "r",
        .read "v" "p"]
      "  int&& r = std::move(int{1});\n  return r;\n"
  , t "temporary_parameter_within_full_expression" "expr.call#7"
      [.call (some "k") "keep" [] [one], .read "v" "k", .endFullExpression]
      "  return *keep(1);\n"
  , t "temporary_parameter_does_not_extend" "class.temporary#6"
      [.call (some "k") "keep" [] [one], .endFullExpression, .read "v" "k"]
      "  const int* k = keep(1);\n  return *k;\n"
  , t "temporary_passed_through_dangles" "class.temporary#6"
      [.call (some "k") "pass" [] [one], .ref "r" (.lref cint) (.lvalue "k"), .endFullExpression, .useRef "p" "r",
        .read "v" "p"]
      "  const int& r = pass(1);\n  return r;\n"
  , t "temporary_passed_through_lvalue" "class.temporary#6"
      (x1 ++ [.call (some "k") "pass" [] [.lvalue "px"], .ref "r" (.lref cint) (.lvalue "k"), .endFullExpression,
        .useRef "p" "r", .read "v" "p"])
      "  int x = 1;\n  const int& r = pass(x);\n  return r;\n"
  , t "temporary_braced_aggregate_extends" "class.temporary#6"
      ([.varRefs "a" cS [("mp", pair)], .endFullExpression, .addr "pa" "a"] ++ readPair "pa")
      "  S a{1, {2, 3}};\n  return a.mp.a;\n"
  , t "temporary_new_initializer_within" "class.temporary#6"
      ([.newRefs "p" cS [("mp", pair)]] ++ readPair "p" ++ [.endFullExpression, .delete "p"])
      "  S* p;\n  int v = (p = new S{1, {2, 3}})->mp.a;\n  delete p;\n  return v;\n"
  , t "temporary_new_initializer_dangles" "class.temporary#6"
      ([.newRefs "p" cS [("mp", pair)], .endFullExpression] ++ readPair "p" ++ [.delete "p"])
      "  S* p = new S{1, {2, 3}};\n  int v = p->mp.a;\n  delete p;\n  return v;\n"
  , t "temporary_parenthesized_aggregate_dangles" "class.temporary#6"
      ([.varRefs "a" cS [("mp", pair)] true, .endFullExpression, .addr "pa" "a"] ++ readPair "pa")
      "  S a(1, {2, 3});\n  return a.mp.a;\n"
  , t "temporary_reference_member_extends_recursively" "class.temporary#6"
      [.ref "s" (.lref (.const cR)) r1, .endFullExpression, .useRef "ps" "s", .refMember "q" "ps" "m", .read "v" "q"]
      "  const R& s = R{1};\n  return s.m;\n"
  , t "temporary_reference_member_ends_with_block" "class.temporary#6"
      [.beginBlock, .ref "s" (.lref (.const cR)) r1, .endFullExpression, .useRef "ps" "s", .refMember "q" "ps" "m",
        .endBlock, .read "v" "q"]
      "  const int* q;\n  {\n    const R& s = R{1};\n    q = &s.m;\n  }\n  return *q;\n"
  , t "temporary_cast_extends" "class.temporary#6"
      [.ref "b" (.lref cint) (.cast (.prvalue int (.scalar 0)) (.lref cint)), .endFullExpression, .useRef "p" "b",
        .read "v" "p"]
      "  const int& b = static_cast<const int&>(0);\n  return b;\n"
  , t "temporary_cast_binds_no_lvalue_reference" "dcl.init.ref#5"
      [.ref "b" (.lref cint) (.cast (.prvalue int (.scalar 0)) (.lref int))]
      "  const int& b = static_cast<int&>(0);\n  (void)b;\n  return 0;\n" none
  , t "temporary_base_extends_whole" "class.temporary#6"
      [.ref "b" (.lref (.const cE)) (.base (.prvalue cD (.braces [4, 5])) 0), .endFullExpression, .useRef "p" "b",
        .member "pe" "p" 0, .read "v" "pe"]
      "  const E& b = D{4, 5};\n  return b.e;\n"
  , t "temporary_backing_array_extends" "dcl.init.list#6"
      ([.initList "il" cIL cA3 [1, 2, 3], .endFullExpression, .addr "pil" "il"] ++ readList)
      "  std::initializer_list<int> il = {1, 2, 3};\n  return il.begin()[1];\n"
  , t "temporary_backing_array_returned_dangles" "stmt.return#5"
      ([.var "il" cIL, .addr "pil" "il", .call none "list" ["pil"], .endFullExpression] ++ readList)
      "  std::initializer_list<int> il = list();\n  return il.begin()[1];\n"
      (extra := "constexpr std::initializer_list<int> list() { return {1, 2, 3}; }\n")
  , t "temporary_for_range_extends" "class.temporary#7"
      [.beginBlock, .call (some "k") "passP" [] [pair], .forRange "r" (.lref (.const cP)) (.lvalue "k"),
        .endFullExpression, .useRef "p" "r", .member "pa" "p" 0, .read "v" "pa"]
      "  int v = 0;\n  for (int e : passP(P{2, 3}))\n    v = e;\n  return v;\n"
  , t "temporary_outside_for_range_dangles" "class.temporary#6"
      [.call (some "k") "passP" [] [pair], .ref "r" (.lref (.const cP)) (.lvalue "k"), .endFullExpression,
        .useRef "p" "r", .member "pa" "p" 0, .read "v" "pa"]
      "  const P& r = passP(P{2, 3});\n  return r.a;\n"
  , t "temporary_structured_binding_ends" "class.temporary#10"
      [.beginBlock, .call (some "k") "passP" [] [pair], .structuredBinding "e" (.lref (.const cP)) (.lvalue "k") ["a", "b"],
        .useRef "p" "b", .read "v" "p"]
      "  const auto& [a, b] = passP(P{2, 3});\n  return b;\n"
  , t "temporary_structured_binding_extends" "class.temporary#6"
      [.beginBlock, .structuredBinding "e" (.lref (.const cP)) pair ["a", "b"], .useRef "p" "b", .read "v" "p"]
      "  const auto& [a, b] = P{2, 3};\n  return b;\n"
  , t "temporary_mem_initializer" "class.base.init#8"
      [.var "a" cA]
      "  A a;\n  (void)a;\n  return 0;\n" none
      (extra := "struct A { constexpr A() : v(42) {} const int& v; };\n")
  , t "temporary_default_member_initializer" "class.base.init#13"
      [.var "b" cB]
      "  B b;\n  (void)b;\n  return 0;\n" none
      (extra := "struct B { constexpr B() {} const int& v = 42; };\n")
  , t "temporary_mem_initializer_to_member" "class.base.init#8"
      [.var "c" cC, .addr "pc" "c", .refMember "q" "pc" "r", .read "v" "q"]
      "  C c;\n  return c.r;\n"
  , t "temporary_returned" "stmt.return#6"
      [.call (some "k") "temp" [], .read "v" "k"]
      "  return temp();\n" (extra := "constexpr const int& temp() { return 42; }\n")
  , t "temporary_returned_local" "stmt.return#6"
      [.call (some "k") "local" [], .read "v" "k"]
      "  return local();\n" (extra := "constexpr const int& local() {\n  int x = 1;\n  return x;\n}\n") ]

/-! ## The trait (`Program.referenceConstructsFromTemporary`) -/

/-- A case of the trait: the two types, the model's answer, and the case
that asserts it. -/
structure TraitCase where
  case : Case
  target : Ty
  source : Ty
  expected : Bool

/-- The classes of `Program.temporaryProgram`. Nothing is defined: the
trait is asked in an unevaluated operand. -/
def traitClasses : String :=
  "struct T {};\nstruct S { S(const T&); };\n" ++
  "struct Into { operator int&(); };\nstruct Makes { operator int() const; };\n"

/-- A type as part of a file name. -/
def slug (t : Ty) : String :=
  ((ty t).replace "&&" "_rref").replace "&" "_lref" |>.replace "const " "const_" |>.replace " " "_"
    |>.replace "*" "_ptr"

/-- The case for `T` and `U`, if the model answers. -/
def traitCase (t u : Ty) : Option TraitCase :=
  match Program.temporaryProgram.referenceConstructsFromTemporary t u with
  | .ok b =>
    let cpp := traitClasses ++
      s!"static_assert(__reference_constructs_from_temporary({ty t}, {ty u}) == {b});\n"
    some { target := t, source := u, expected := b
           case := { name := s!"trait_temporary_{slug t}_from_{slug u}", cite := cite "meta.unary.prop#5"
                     program := [], query := .raw cpp true, prelude := ""
                     source := "computed by Program.referenceConstructsFromTemporary" } }
  | _ => none

private def scalars : List Ty := [int, long, .named "bool", .named "double"]

/-- `const D&`, `D&` and `D&&` against `S`, `S&` and `S&&`, for `D` and
`S` among `int`, `long`, `bool` and `double`: the scalar conversions of
`scalar_conversion_binds_temporary` and `trait_matches_machine`, and
`double` beside them. A pointer to `bool`, the one pointer conversion
the fragment has. -/
def scalarPairs : List (Ty × Ty) :=
  let targets : List Ty := scalars.flatMap fun d => [.lref (.const d), .lref d, .rref d]
  let sources : List Ty := scalars.flatMap fun s => [s, .lref s, .rref s]
  let pointers : List (Ty × Ty) :=
    [(.lref (.const (.named "bool")), .lref (.ptr int)), (.lref (.const (.named "bool")), .ptr int)]
  (targets.flatMap fun t => sources.map fun u => (t, u)) ++ pointers

/-- The class cases of `reference_constructs_from_temporary_cases`: a
converting constructor, and a conversion function to a reference and
to an object type, from each category. -/
def classPairs : List (Ty × Ty) :=
  let cS : Ty := .named "S"
  let targets : List Ty := [.lref (.const cS), .lref cS, .rref cS, .lref cint, .lref int, .rref int]
  let sources : List Ty := ["T", "S", "Into", "Makes"].flatMap fun n => [.named n, .lref (.named n), .rref (.named n)]
  targets.flatMap fun t => sources.map fun u => (t, u)

/-- The trait cases the model answers. -/
def traitCases : List TraitCase := (scalarPairs ++ classPairs).filterMap fun (t, u) => traitCase t u


/-! ## Special cases (`Overload/Object/Reference.lean`) -/

/-- A case of a constructor of `Special`, stated by hand. -/
private def special (name cite' ctor : String) (wellFormed : Bool) (cpp : String) : Case :=
  { name, cite := cite cite', program := [], query := .raw cpp wellFormed, prelude := ""
    source := s!"stated by hand for Special.{ctor}; the model lists the rule and does not compute it" }

/-- The cases of the special cases added on 28 December 2026. -/
def specialCases : List Case :=
  [ special "special_undefined_binding_null" "dcl.ref#6" "undefinedBinding" false
      ("constexpr bool f() {\n" ++
       "  int* p = nullptr;\n" ++
       "  int& r = *p;\n" ++
       "  (void)r;\n" ++
       "  return true;\n" ++
       "}\n" ++
       "// binding through a null pointer is undefined, so not a constant expression\n" ++
       "static_assert(f());\n")
  , special "special_undefined_binding_pointer_store" "dcl.ref#6" "undefinedBinding" true
      ("constexpr bool f() {\n" ++
       "  int* p = nullptr;\n" ++
       "  int* q = p;\n" ++
       "  return q == nullptr;\n" ++
       "}\n" ++
       "static_assert(f());\n")
  , special "special_type_measures_referent" "expr.sizeof#2.sentence-1" "referenceTypeMeasuresReferent" true
      ("#include <typeinfo>\n" ++
       "struct M { char& m; };\n" ++
       "struct P { char* m; };\n" ++
       "static_assert(sizeof(char&) == 1);\n" ++
       "static_assert(alignof(char&) == 1);\n" ++
       "static_assert(typeid(char&) == typeid(char));\n" ++
       "static_assert(sizeof(M) == sizeof(P));\n" ++
       "static_assert(alignof(M) == alignof(P));\n")
  , special "special_capture_names_referent" "expr.prim.lambda.capture#13.sentence-1" "capturedReferenceNamesReferent" true
      ("constexpr auto make(int& r) { return [&r] { return r; }; }\n" ++
       "constexpr bool f() {\n" ++
       "  int x = 4;\n" ++
       "  auto g = make(x);\n" ++
       "  return g() == 4;\n" ++
       "}\n" ++
       "static_assert(f());\n")
  , special "special_capture_pointer_dangles" "expr.prim.lambda.capture#13.sentence-1" "capturedReferenceNamesReferent" false
      ("constexpr auto make(int* p) { return [&p] { return *p; }; }\n" ++
       "constexpr bool f() {\n" ++
       "  int x = 4;\n" ++
       "  auto g = make(&x);\n" ++
       "  return g() == 4;\n" ++
       "}\n" ++
       "// the closure reads p after its lifetime, so not a constant expression\n" ++
       "static_assert(f());\n")
  , special "special_member_not_standard_layout" "class.prop#2" "referenceMemberNotStandardLayout" true
      ("#include <type_traits>\n" ++
       "struct R { int& m; int n; };\n" ++
       "struct P { int* m; int n; };\n" ++
       "static_assert(!std::is_standard_layout_v<R>);\n" ++
       "static_assert(std::is_standard_layout_v<P>);\n" ++
       "static_assert(sizeof(R) == sizeof(P));\n")
  , special "special_member_default_constructor_deleted" "class.default.ctor#2" "referenceMemberDeletesDefaultConstructor" true
      ("#include <type_traits>\n" ++
       "struct R { int& m; };\n" ++
       "struct P { int* const m; };\n" ++
       "static_assert(!std::is_default_constructible_v<R>);\n" ++
       "static_assert(!std::is_default_constructible_v<P>);\n" ++
       "constexpr P p{};\n" ++
       "static_assert(p.m == nullptr);\n")
  , special "special_member_aggregate_empty_refused" "dcl.init.aggr#6" "referenceMemberDeletesDefaultConstructor" false
      ("struct R { int& m; };\n" ++
       "// an aggregate's reference member with no initializer is ill-formed\n" ++
       "constexpr R r{};\n")
  , special "special_member_trivially_copyable" "class.prop#1" "referenceMemberTriviallyCopyable" true
      ("#include <type_traits>\n" ++
       "struct R { int& m; };\n" ++
       "static_assert(std::is_trivially_copyable_v<R>);\n" ++
       "static_assert(!std::is_copy_assignable_v<R>);\n")
  , special "special_converted_bit_field" "class.bit#3.sentence-2" "convertedTemporary" true
      ("struct S { int b : 4; };\n" ++
       "constexpr bool f() {\n" ++
       "  S s{1};\n" ++
       "  const int& r = s.b;\n" ++
       "  s.b = 2;\n" ++
       "  return r == 1;\n" ++
       "}\n" ++
       "static_assert(f());\n")
  , special "special_converted_bit_field_nonconst_refused" "class.bit#3.sentence-2" "convertedTemporary" false
      ("struct S { int b : 4; };\n" ++
       "void f() {\n" ++
       "  S s{1};\n" ++
       "  // a non-const lvalue reference does not bind a bit-field\n" ++
       "  int& r = s.b;\n" ++
       "  (void)r;\n" ++
       "}\n")
  , special "special_converted_rvalue_reference" "dcl.init.ref#5" "convertedTemporary" true
      ("constexpr bool f() {\n" ++
       "  int i = 1;\n" ++
       "  double&& r = i;\n" ++
       "  r = 5;\n" ++
       "  return i == 1 && r == 5;\n" ++
       "}\n" ++
       "static_assert(f());\n")
  , special "special_converted_rvalue_same_type_refused" "dcl.init.ref#5" "convertedTemporary" false
      ("void f() {\n" ++
       "  int i = 1;\n" ++
       "  // an rvalue reference does not bind an lvalue of its own type\n" ++
       "  int&& r = i;\n" ++
       "  (void)r;\n" ++
       "}\n")
  , special "special_forwarding_partial_ordering" "temp.deduct.partial#9" "forwardingReference" true
      ("template <class T> constexpr int f(T&) { return 1; }\n" ++
       "template <class T> constexpr int f(T&&) { return 2; }\n" ++
       "constexpr bool g() {\n" ++
       "  int i = 0;\n" ++
       "  const int c = 0;\n" ++
       "  return f(i) == 1 && f(c) == 1 && f(0) == 2;\n" ++
       "}\n" ++
       "static_assert(g());\n")
  ]

/-- Every machine case of this module. -/
def cases : List ObjectCase := referenceCases ++ temporaryCases

/-- The cases the harness compiles. -/
def harnessCases : List Case := cases.map (·.case) ++ traitCases.map (·.case) ++ specialCases

end Overload.Object.ReferenceEmit
