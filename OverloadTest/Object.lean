-- OverloadTest/Object.lean                                           -*-lean-*-
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Overload.Object.Machine

/-! Tests of the object model's abstract machine: lifetime, storage
reuse, transparent replacement, `std::launder`, `std::start_lifetime_as`,
unions, indeterminate and erroneous values, block exit. -/

open Overload Overload.Object Overload.Object.Machine

private def int : Ty := .named "int"
private def uchar : Ty := .named "unsigned char"
private def short : Ty := .named "short"
private def cX : Ty := .named "X"
private def cC : Ty := .named "C"
private def cPair : Ty := .named "Pair"
private def cB : Ty := .named "B"
private def cT : Ty := .named "T"
private def cU : Ty := .named "U"

/-- `struct X { int n; }; struct C { int i; }; struct Pair { short a; short b; };
struct B { ~B(); int b; }; struct T { T() {} int x; }; union U { int i; short s; };` -/
private def model : Model :=
  { program :=
      [ .class "X", .member cX { name := "n", ty := int }
      , .class "C", .member cC { name := "i", ty := int }
      , .class "Pair", .member cPair { name := "a", ty := short }, .member cPair { name := "b", ty := short }
      , .class "B", .special cB { kind := .dtor }, .member cB { name := "b", ty := int }
      , .class "T", .special cT { kind := .defaultCtor }, .member cT { name := "x", ty := int } ]
    unions := [("U", [{ name := "i", ty := int }, { name := "s", ty := short }])] }

private def value (b : Behavior State) (v : String) : Option Value := b.state?.bind (·.val? v)

-- Sizes and layout.
#guard model.sizeOf int == 4
#guard model.sizeOf cPair == 4
#guard model.sizeOf cU == 4
#guard model.layout cPair == [(short, 0), (short, 2)]
-- `T` has a trivial copy constructor and a trivial destructor, so it is an implicit-lifetime class.
#guard model.implicitLifetime cPair && model.implicitLifetime cU && model.implicitLifetime cT
#guard !model.implicitLifetime cB
#guard model.nontrivialDtor cB && !model.nontrivialDtor cX

-- `int x; auto v = x;` has erroneous behaviour and an erroneous value.
private def readUninit := run model [.var "x" int, .addr "p" "x", .read "v" "p"]
#guard readUninit.isErroneous
#guard value readUninit "v" == some .erroneous

-- `int x [[indeterminate]]; auto v = x;` is undefined.
#guard (run model [.var "x" int .default true, .addr "p" "x", .read "v" "p"]) == .undefined .indeterminateValue

-- `int x = 5;` reads 5; `int x{};` reads 0.
#guard value (run model [.var "x" int (.scalar 5), .addr "p" "x", .read "v" "p"]) "v" == some (.int 5)
#guard value (run model [.var "x" int .value, .addr "p" "x", .read "v" "p"]) "v" == some (.int 0)

-- `int* p = new int; auto v = *p;` is undefined: dynamic storage is indeterminate.
#guard (run model [.newObject "p" int, .read "v" "p"]) == .undefined .indeterminateValue

-- `static int x; auto v = x;` reads 0.
#guard value (run model [.staticVar "x" int, .addr "p" "x", .read "v" "p"]) "v" == some (.int 0)

-- A negative value round-trips through two's complement.
#guard value (run model [.var "x" int (.scalar (-7)), .addr "p" "x", .read "v" "p"]) "v" == some (.int (-7))

/-! [ptr.launder]/6: a const complete object is not transparently
replaceable, so the old pointer does not refer to the new object and
`std::launder` does. -/
private def launderExample (tail : Trace) : Behavior State :=
  run model
    ([ .newObject "p" (.const cX) (.braces [3])
     , .member "pn" "p" 0, .read "a" "pn"
     , .cast "q" cX "p"
     , .placementNew "p2" (.const cX) "q" (.braces [5]) ] ++ tail)

#guard value (launderExample []) "a" == some (.int 3)
#guard (launderExample [.member "pn2" "p" 0, .read "b" "pn2"]) == .undefined .outsideLifetime
#guard value (launderExample [.launder "l" "p", .member "ln" "l" 0, .read "c" "ln"]) "c" == some (.int 5)

/-! [basic.life]/10: a non-const complete object of the same type is
transparently replaced, so the old pointer refers to the new object. -/
private def replaceExample : Behavior State :=
  run model
    [ .var "c" cC (.braces [1]), .addr "p" "c"
    , .destroy "p", .placementNew "p2" cC "p" (.braces [2])
    , .member "pi" "p" 0, .read "v" "pi" ]
#guard value replaceExample "v" == some (.int 2)

-- Reading through the old pointer after the destructor and before the new object is undefined.
#guard (run model [.var "c" cC (.braces [1]), .addr "p" "c", .destroy "p", .member "pi" "p" 0]) ==
  .undefined .outsideLifetime

-- A second destructor call is undefined ([class.dtor]/18).
#guard (run model [.var "c" cC (.braces [1]), .addr "p" "c", .destroy "p", .destroy "p"]) ==
  .undefined .destructorOutsideLifetime

/-! `std::start_lifetime_as`: reading an `int`'s storage as a `Pair`
is undefined; after `start_lifetime_as<Pair>` it is defined and the
bytes are the `int`'s. -/
private def reinterpret (tail : Trace) : Behavior State :=
  run model ([.var "x" int (.scalar 0x00020001), .addr "p" "x", .cast "q" cPair "p"] ++ tail)
#guard (reinterpret [.member "qa" "q" 0, .read "v" "qa"]) == .undefined .typeInaccessible
#guard value (reinterpret [.startLifetimeAs "r" cPair "p", .member "ra" "r" 0, .read "v" "ra"]) "v" == some (.int 1)
#guard value (reinterpret [.startLifetimeAs "r" cPair "p", .member "rb" "r" 1, .read "v" "rb"]) "v" == some (.int 2)
-- The `int`'s lifetime ended when its storage was reused.
#guard (reinterpret [.startLifetimeAs "r" cPair "p", .read "v" "p"]) == .undefined .outsideLifetime
-- `start_lifetime_as` of a type that is not implicit-lifetime is ill-formed.
#guard (reinterpret [.startLifetimeAs "r" cB "p"]) == .illFormed .notImplicitLifetime

/-! Implicit object creation: `malloc` then member writes through `X*`
([intro.object]/15). -/
#guard value (run model [.malloc "m" 4, .cast "p" cX "m", .member "pn" "p" 0, .write "pn" 7, .read "v" "pn"]) "v" ==
  some (.int 7)

/-! A byte buffer: bytes stored one at a time, then read as a `Pair`,
which the buffer's creation implicitly created; stored again and read as
an `int`, which nothing created, undefined until `start_lifetime_as`. -/
private def buffer (tail : Trace) : Behavior State :=
  run model ([.var "buf" uchar .default false 8, .addr "b" "buf", .storeBytes "b" [1, 0, 2, 0]] ++ tail)
#guard value (buffer [.cast "q" cPair "b", .member "qa" "q" 0, .read "v" "qa"]) "v" == some (.int 1)
#guard (buffer [.cast "q" cPair "b", .member "qa" "q" 0, .read "v" "qa", .storeBytes "b" [9, 0, 0, 0],
                .cast "r" int "b", .read "w" "r"]) == .undefined .typeInaccessible
#guard value (buffer [.cast "q" cPair "b", .member "qa" "q" 0, .read "v" "qa", .storeBytes "b" [9, 0, 0, 0],
                .startLifetimeAs "r" int "b", .read "w" "r"]) "w" == some (.int 9)
-- `memcpy` implicitly creates objects in its destination, so no call is needed after it.
#guard value (buffer [.cast "q" cPair "b", .member "qa" "q" 0, .read "v" "qa",
                .var "y" int (.scalar 9), .addr "py" "y", .memcpy "b" "py" 4,
                .cast "r" int "b", .read "w" "r"]) "w" == some (.int 9)

/-! Unions: assignment to a member begins its lifetime and ends the
other's ([class.union.general]/5); reading the inactive member is
undefined. -/
private def unionExample (tail : Trace) : Behavior State :=
  run model ([.var "u" cU, .addr "pu" "u", .member "pi" "pu" 0, .member "ps" "pu" 1, .write "pi" 5] ++ tail)
#guard value (unionExample [.read "v" "pi"]) "v" == some (.int 5)
#guard (unionExample [.read "v" "ps"]) == .undefined .inactiveMember
#guard value (unionExample [.write "ps" 3, .read "v" "ps"]) "v" == some (.int 3)
#guard (unionExample [.write "ps" 3, .read "v" "pi"]) == .undefined .inactiveMember
-- `U u;` activates no member; `U u{};` activates the first.
#guard (run model [.var "u" cU, .addr "pu" "u", .member "pi" "pu" 0, .read "v" "pi"]) == .undefined .inactiveMember
#guard value (run model [.var "u" cU .value, .addr "pu" "u", .member "pi" "pu" 0, .read "v" "pi"]) "v" == some (.int 0)

/-! Block exit: a destroyed object with a non-trivial destructor whose
storage holds no object of its type is undefined ([basic.life]/11); one
replaced by an object of the same type is fine. -/
#guard (run model [.var "b" cB, .addr "p" "b", .destroy "p", .endBlock]) == .undefined .implicitDestructor
#guard (run model [.var "b" cB, .addr "p" "b", .destroy "p", .placementNew "p2" cB "p", .endBlock]).isDefined
#guard (run model [.var "b" cB, .addr "p" "b", .destroy "p", .placementNew "p2" cX "p", .endBlock]) ==
  .undefined .implicitDestructor
#guard (run model [.var "c" cC, .addr "p" "c", .destroy "p", .endBlock]).isDefined

-- A pointer into released storage is invalid.
#guard (run model [.newObject "p" int (.scalar 1), .delete "p", .read "v" "p"]) == .undefined .invalidPointer
#guard (run model [.beginBlock, .var "x" int (.scalar 1), .addr "p" "x", .endBlock, .read "v" "p"]) ==
  .undefined .invalidPointer

/-! `T() {}` leaves `x` erroneous although `T t{};` has an initializer
([dcl.attr.indet]/3). -/
#guard (run model [.var "t" cT .value, .addr "p" "t", .member "px" "p" 0, .read "v" "px"]).isErroneous

-- `now_init` is the identity on the pointer and changes no object.
#guard value (run model [.var "x" int (.scalar 3), .addr "p" "x", .nowInit "q" "p", .read "v" "q"]) "v" == some (.int 3)

/-! Calls: the callee runs on the caller's objects with its own names, a
returned pointer to a callee's automatic object is invalid, and an
unknown function is ill-formed. -/
private def withFns : Model :=
  { model with functions :=
      [ { name := "set", params := [("p", int)], body := [.write "p" 9] }
      , { name := "local", body := [.var "x" int (.scalar 1), .addr "r" "x"], ret := some "r" }
      , { name := "shadow", params := [("p", int)], body := [.var "x" int (.scalar 5), .write "p" 2] } ] }
#guard value (run withFns [.var "x" int (.scalar 1), .addr "p" "x", .call none "set" ["p"], .read "v" "p"]) "v" ==
  some (.int 9)
#guard (run withFns [.call (some "r") "local" [], .read "v" "r"]) == .undefined .invalidPointer
-- The callee's `x` does not replace the caller's.
#guard value (run withFns [.var "x" int (.scalar 1), .addr "p" "x", .call none "shadow" ["p"], .addr "p2" "x",
  .read "v" "p2"]) "v" == some (.int 2)
#guard (run withFns [.call none "nothing" []]) == .illFormed (.badCall "nothing")

/-! Destructor bodies and the period of destruction: the body runs with
`this` bound and the members alive, the members are destroyed after it,
and a class without a body is destroyed as before. -/
private def cK : Ty := .named "K"
private def cJ : Ty := .named "J"
/-- `struct K { ~K() { n = 4; } int n; }; struct J { K k; };` -/
private def withDtors : Model :=
  { model with
      program := model.program ++
        [ .class "K", .special cK { kind := .dtor }, .member cK { name := "n", ty := int }
        , .class "J", .member cJ { name := "k", ty := cK } ]
      dtors := [ { cls := cK, body := [.member "pn" "this" 0, .write "pn" 4] } ] }
#guard withDtors.runsDtorBody cK && withDtors.runsDtorBody cJ && !withDtors.runsDtorBody cX
-- The body's write lands before the member's lifetime ends: the bytes hold 4 afterwards.
#guard ((run withDtors [.var "k" cK .value, .addr "p" "k", .member "pn" "p" 0, .destroy "p"]).state?.map fun s =>
  Machine.bytesAt s 0 0 1) == some [Byte.byte 4]
-- The read after it is outside the lifetime.
#guard run withDtors [.var "k" cK .value, .addr "p" "k", .member "pn" "p" 0, .destroy "p", .read "v" "pn"] ==
  .undefined .outsideLifetime
-- A class with no body of its own runs its member's: `J`'s implicit destructor destroys `k`.
#guard ((run withDtors [.var "j" cJ .value, .addr "p" "j", .destroy "p"]).state?.map fun s =>
  Machine.bytesAt s 0 0 1) == some [Byte.byte 4]
-- Block exit and `delete` run it too.
#guard (run withDtors [.beginBlock, .var "j" cJ .value, .endBlock]).isDefined
#guard (run withDtors [.newObject "p" cJ .value, .delete "p"]).isDefined
-- Destroying twice is undefined, with a body as without.
#guard run withDtors [.var "k" cK .value, .addr "p" "k", .destroy "p", .destroy "p"] ==
  .undefined .destructorOutsideLifetime
-- The wrong class is undefined before any body runs.
#guard run withDtors [.var "k" cK .value, .addr "p" "k", .cast "q" cJ "p", .destroy "q"] == .undefined .wrongDestructor
-- A class without a body is untouched by the new path: `B` as before.
#guard (run withDtors [.var "b" cB .value, .addr "p" "b", .destroy "p"]) ==
  (run model [.var "b" cB .value, .addr "p" "b", .destroy "p"])

/-! Pointers held by objects: the value is beside the bytes, a byte write
over it destroys it, and the checks are those of any assignment. -/
private def pint : Ty := .ptr int
private def cHd : Ty := .named "Hd"
/-- `struct Hd { int* p; };` -/
private def withPtrs : Model :=
  { model with program := model.program ++ [ .class "Hd", .member cHd { name := "p", ty := pint } ] }
private def hd : Trace :=
  [.var "x" int (.scalar 3), .addr "px" "x", .var "h" cHd .value, .addr "ph" "h", .member "pp" "ph" 0]
#guard withPtrs.sizeOf pint == 8 && withPtrs.sizeOf cHd == 8
#guard withPtrs.implicitLifetime cHd && withPtrs.triviallyCopyable cHd
#guard value (run withPtrs (hd ++ [.storePtr "pp" "px", .loadPtr "q" "pp", .read "v" "q"])) "v" == some (.int 3)
-- A pointer variable of pointer type is an object like any other.
#guard value (run withPtrs [.var "x" int (.scalar 3), .addr "px" "x", .var "p" pint, .addr "pp" "p",
  .storePtr "pp" "px", .loadPtr "q" "pp", .read "v" "q"]) "v" == some (.int 3)
-- Bytes written over a pointer destroy its value: the model cannot read it back.
#guard run withPtrs (hd ++ [.storePtr "pp" "px", .storeBytes "pp" [1, 1, 1, 1, 1, 1, 1, 1], .loadPtr "q" "pp"]) ==
  .undefined .invalidRepresentation
-- One byte written over it destroys it too. The reason is the model's, not
-- the Standard's: the bytes under a held pointer are indeterminate
-- (`decisions.md#pointer-members`).
#guard run withPtrs (hd ++ [.storePtr "pp" "px", .storeBytes "pp" [1], .loadPtr "q" "pp"]) ==
  .undefined .indeterminateValue
-- Zero bytes are the null pointer value however they got there.
#guard (run withPtrs (hd ++ [.storePtr "pp" "px", .storeBytes "pp" [0, 0, 0, 0, 0, 0, 0, 0], .loadPtr "q" "pp",
  .read "v" "q"])) == .undefined .nullPointer
-- The glvalue's type must be the object's: an `int` is not a pointer, nor a pointer an `int`.
#guard run withPtrs (hd ++ [.loadPtr "q" "px"]) == .undefined .typeInaccessible
#guard run withPtrs (hd ++ [.storePtr "px" "px"]) == .undefined .typeInaccessible
-- A const holder's pointer cannot be reseated; what it points to can still be written.
#guard run withPtrs [.var "x" int (.scalar 3), .addr "px" "x", .var "h" (.const cHd) .value, .addr "ph" "h",
  .member "pp" "ph" 0, .storePtr "pp" "px"] == .undefined .modifiesConst
-- Outside its lifetime a pointer object is neither read nor written.
#guard run withPtrs (hd ++ [.storePtr "pp" "px", .destroy "ph", .loadPtr "q" "pp"]) == .undefined .outsideLifetime
-- Assignment needs two objects of one type.
#guard run withPtrs (hd ++ [.assign "ph" "px"]) == .undefined .typeInaccessible
#guard value (run withPtrs [.var "a" int (.scalar 1), .var "b" int (.scalar 2), .addr "pa" "a", .addr "pb" "b",
  .assign "pa" "pb", .read "v" "pa"]) "v" == some (.int 2)
-- A pointer to an automatic object dangles when the object's block ends.
#guard run withPtrs [.var "h" cHd .value, .addr "ph" "h", .member "pp" "ph" 0, .beginBlock,
  .var "x" int (.scalar 3), .addr "px" "x", .storePtr "pp" "px", .endBlock, .loadPtr "q" "pp", .read "v" "q"] ==
  .undefined .invalidPointer

/-! References: bindings of the state, with no object. -/
private def cRf : Ty := .named "Rf"
private def cNest : Ty := .named "Nest"
/-- `struct Rf { int& r; const int& c; }; struct Nest { Rf f; };` -/
private def withRefs : Model :=
  { model with program := model.program ++
      [ .class "Rf", .member cRf { name := "r", ty := .lref int }, .member cRf { name := "c", ty := .lref (.const int) }
      , .class "Nest", .member cNest { name := "f", ty := cRf } ] }
private def xr : Trace := [.var "x" int (.scalar 3), .addr "px" "x"]
#guard withRefs.refMembers cRf == [{ name := "r", ty := .lref int }, { name := "c", ty := .lref (.const int) }]
#guard withRefs.elements cRf == [] && withRefs.holdsReference cNest && !withRefs.holdsReference int
-- Reference elements are bound by name, in declaration order, all of them.
#guard (run withRefs (xr ++ [.varRefs "h" cRf [("r", .lvalue "px"), ("c", .lvalue "px")]])).isDefined
#guard run withRefs (xr ++ [.varRefs "h" cRf [("c", .lvalue "px"), ("r", .lvalue "px")]]) ==
  .illFormed .referenceUninitialized
#guard run withRefs (xr ++ [.varRefs "h" cRf [("r", .lvalue "px")]]) == .illFormed .referenceUninitialized
-- A reference nested in a member cannot be reached by the initializer, so the aggregate cannot be made.
#guard run withRefs [.varRefs "n" cNest []] == .illFormed .referenceUninitialized
#guard run withRefs [.var "n" cNest (.braces [])] == .illFormed .referenceUninitialized
#guard run withRefs [.newObject "n" cRf (.braces [])] == .illFormed .referenceUninitialized
-- A member of type `const int&` reads as `const int` and cannot be written through; `int&` can.
#guard run withRefs (xr ++ [.varRefs "h" cRf [("r", .lvalue "px"), ("c", .lvalue "px")], .addr "ph" "h",
  .refMember "p" "ph" "c", .write "p" 1]) == .illFormed .constGlvalue
#guard value (run withRefs (xr ++ [.varRefs "h" cRf [("r", .lvalue "px"), ("c", .lvalue "px")], .addr "ph" "h",
  .refMember "p" "ph" "r", .write "p" 9, .refMember "q" "ph" "c", .read "v" "q"])) "v" == some (.int 9)
-- The holder's const is not the referent's ([expr.ref]/8): `const Rf h` still writes through `h.r`.
#guard value (run withRefs (xr ++ [
  .varRefs "h" (.const cRf) [("r", .lvalue "px"), ("c", .lvalue "px")], .addr "ph" "h",
  .refMember "p" "ph" "r", .write "p" 9, .read "v" "px"])) "v" == some (.int 9)
-- A declaration whose type is no reference is refused.
#guard run withRefs (xr ++ [.ref "r" int (.lvalue "px")]) == .illFormed .referenceUninitialized
-- A reference of the wrong type does not bind directly.
#guard run withRefs (xr ++ [.ref "r" (.lref (.named "long")) (.lvalue "px")]) == .illFormed .cannotBind
-- An inner reference of the same name hides the outer one until its block ends.
#guard value (run withRefs (xr ++ [.var "y" int (.scalar 4), .addr "py" "y", .ref "r" (.lref int) (.lvalue "px"),
  .beginBlock, .ref "r" (.lref int) (.lvalue "py"), .useRef "p" "r", .read "a" "p", .endBlock,
  .useRef "q" "r", .read "b" "q"])) "b" == some (.int 3)
-- A reference to an automatic object of an inner block cannot be declared outside it, but a member can be left dangling.
#guard run withRefs [.var "x" int (.scalar 3), .addr "px" "x", .newObject "y" int (.scalar 1),
  .varRefs "h" cRf [("r", .lvalue "y"), ("c", .lvalue "px")], .addr "ph" "h", .delete "y",
  .refMember "p" "ph" "c", .read "v" "p", .refMember "q" "ph" "r", .read "w" "q"] == .undefined .invalidPointer

/-! Temporaries: destroyed with their full-expression unless a binding
site extends them. -/
private def cTd : Ty := .named "Td"
private def cTr : Ty := .named "Tr"
/-- `struct Td { ~Td() { } int n; }; struct Tr { const Td& t; };`
`void use(const Td& a, const Td& b) {}` -/
private def withTemps : Model :=
  { model with
      program := model.program ++
        [ .class "Td", .special cTd { kind := .dtor }, .member cTd { name := "n", ty := int }
        , .class "Tr", .member cTr { name := "t", ty := .lref (.const cTd) } ]
      dtors := model.dtors ++ [ { cls := cTd, body := [.member "pn" "this" 0, .read "seen" "pn"] } ]
      functions := model.functions ++
        [ { name := "use", refParams := [("a", .lref (.const cTd)), ("b", .lref (.const cTd))] } ] }
private def aliveCount (b : Behavior State) : Option Nat :=
  b.state?.map fun s => (s.objects.filter (·.life == .alive)).length
-- A temporary of a class with a destructor body is destroyed by it at the end of the full-expression.
#guard aliveCount (run withTemps [.temporary "t" cTd .value]) == some 2
#guard aliveCount (run withTemps [.temporary "t" cTd .value, .endFullExpression]) == some 0
-- Two temporaries of one full-expression, both arguments, both gone after it and not before.
#guard aliveCount (run withTemps [.call none "use" [] [.prvalue cTd .value, .prvalue cTd .value]]) == some 4
#guard aliveCount (run withTemps [.call none "use" [] [.prvalue cTd .value, .prvalue cTd .value],
  .endFullExpression]) == some 0
-- The wrong number of reference arguments is no call.
#guard run withTemps [.call none "use" [] [.prvalue cTd .value]] == .illFormed (.badCall "use")
-- An extended temporary with a destructor body is destroyed at block exit, after the full-expression.
#guard aliveCount (run withTemps [.beginBlock, .ref "r" (.lref (.const cTd)) (.prvalue cTd .value),
  .endFullExpression]) == some 2
#guard aliveCount (run withTemps [.beginBlock, .ref "r" (.lref (.const cTd)) (.prvalue cTd .value),
  .endFullExpression, .endBlock]) == some 0
-- An aggregate's reference member extends its temporary to the aggregate's block.
#guard aliveCount (run withTemps [.beginBlock, .varRefs "h" cTr [("t", .prvalue cTd .value)], .endFullExpression])
  == some 3
#guard aliveCount (run withTemps [.beginBlock, .varRefs "h" cTr [("t", .prvalue cTd .value)], .endFullExpression,
  .endBlock]) == some 0
-- An end of full-expression with no temporaries does nothing, and ends no reference.
#guard value (run withTemps [.var "x" int (.scalar 3), .addr "px" "x", .ref "r" (.lref int) (.lvalue "px"),
  .endFullExpression, .endFullExpression, .useRef "p" "r", .read "v" "p"]) "v" == some (.int 3)
-- A conversion needs two different scalar types.
#guard run withTemps [.var "x" int (.scalar 3), .addr "px" "x",
  .ref "r" (.lref (.const int)) (.converted "px" int)] == .illFormed .cannotBind
-- A prvalue of a class with a constructor body is outside the fragment.
#guard run { withTemps with ctors := [{ cls := cTd }] } [.temporary "t" cTd .value] == .illFormed .outsideFragment
