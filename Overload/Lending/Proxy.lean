-- Overload/Lending/Proxy.lean                                        -*-lean-*-
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Overload.Lending.Warrant
import Overload.Object.Temporaries
import Overload.Traits

/-!
# The refusal test and the lending declaration against a dangling read

A lend has no type, so two rules on types stand in for it
(`docs/decisions.md#lending-proxy`).

* **The refusal test.** The author of a wrapper refuses to bind a lent
  alternative when its source would be a temporary:
  `reference_constructs_from_temporary` on the source alternative's
  template argument, qualified as the source wrapper is, with an rvalue
  written as a prvalue. The deleted overloads of `optional<T&>` are this
  test.
* **The lending declaration.** The author of a type declares that it
  lends, `enable_borrowed_range`, and a consumer lets a reference out of
  an rvalue only when its type is declared.

The hazard both are for is a read through a handle outside the
referent's lifetime, which the machine reports. Each rule is a checker
over lends, a lend being the types the rule sees and the trace that
happens. Each is compared with the hazard in both directions, alone and
then together. Every theorem is a concrete lend.

A handle here is a pointer: `optional<int&>` without its flag. The
traces keep it in a pointer name of the run.

* **Not sound.** The refusal test accepts lends that reach the hazard:
  the owner's block ends first; the owner's alternative is destroyed
  while lent; a `const&` parameter binds a temporary and a handle made
  from the parameter is returned; a value result that is itself a handle
  into an object that has gone. None is refused by the declaration
  either.
* **Not complete.** The refusal test refuses lends that are free of it:
  a loan to a parameter from a temporary, used within the call; a lent
  unit, whose address nobody reads.
* **The argument, not the accessor.** The trait asked of what the
  accessor yields accepts an rvalue owner, and that lend reaches the
  hazard.
* **The blind spot.** A class that converts to a reference into itself
  and a handle that converts to a reference to its referent have the
  same declarations. The trait answers the same for both, and one lend
  reaches the hazard and the other does not. The declaration tells them
  apart, when it is made.
* **Together.** The two rules refuse different lends, and both have to
  be asked. What both accept still reaches the hazard: every lend from
  an lvalue, and the handle returned by value, which is declared to lend
  and does.
-/

namespace Overload.Lending

open Object Object.Machine

/-- How the source wrapper of a lend is held: `W&`, `const W&`, `W&&` or
`const W&&`. -/
inductive Held where
  | lvalue | constLvalue | rvalue | constRvalue
  deriving Repr, DecidableEq, Inhabited

/-- Is the source on its way out? -/
def Held.departing : Held → Bool
  | .rvalue | .constRvalue => true
  | _ => false

/-- The type the refusal test asks the trait about: the source
alternative's template argument `A` as `A&`, `const A&`, `A` or
`const A`. A reference argument collapses to itself in every column. -/
@[std rule "dcl.ref#7"]
def tested (a : Ty) : Held → Ty
  | .lvalue => Ty.collapse (.lref a)
  | .constLvalue => Program.constLref a
  | .rvalue => a
  | .constRvalue => if a.isRef then a else .const a

/-- What the accessor yields for the wrapper as held. -/
def Read.yielded (r : Read) : Held → Ty
  | .lvalue => r.lvalue
  | .constLvalue => r.constLvalue
  | .rvalue => r.rvalue
  | .constRvalue => r.constRvalue

/-- The refusal test: the lent target would bind a temporary. -/
def refuses (p : Program) (target a : Ty) (h : Held) : Bool :=
  match p.referenceConstructsFromTemporary target (tested a h) with
  | .ok b => b
  | _ => false

/-- The same trait asked of the type the accessor yields. This is not
the refusal test, and `refusal_on_argument_not_on_accessor` is why. -/
def refusesOnAccessor (p : Program) (target : Ty) (r : Read) (h : Held) : Bool :=
  match p.referenceConstructsFromTemporary target (r.yielded h) with
  | .ok b => b
  | _ => false

/-- A lent source is tested as `X&` however it is held: the category and
the `const` of the handle drop out. -/
@[std theorem "dcl.ref#7"]
theorem lent_source_tested_as_lvalue (x : Ty) (h : Held) : tested (.lref x) h = .lref x := by
  cases h <;> simp [tested, Program.constLref, Ty.collapse, Ty.isRef]

/-- The hazard: the run reads outside the lifetime of what it reads,
which for a union member is its not being active, or through a pointer
to storage that has been released. -/
def hazard (m : Model) (t : Trace) : Bool :=
  match run m t with
  | .undefined .outsideLifetime | .undefined .inactiveMember | .undefined .invalidPointer
  | .undefined .noObject => true
  | _ => false

/-- A lend: what a rule on types sees of it, and the trace that
happens. -/
structure Lend where
  /-- The lent alternative of the target: a reference type. -/
  target : Ty
  /-- The source wrapper's class. -/
  wrapper : Ty
  /-- The source alternative's template argument. -/
  argument : Ty
  /-- How the source wrapper is held. -/
  held : Held
  /-- What the lender, the handle and the consumer then do. -/
  trace : Trace
  deriving Repr, Inhabited

/-- The rule sets. -/
inductive Rule where
  /-- The refusal test alone. -/
  | refusal
  /-- The lending declaration alone. -/
  | declaration
  /-- Both: a lend is accepted when neither refuses it. -/
  | both
  deriving Repr, DecidableEq, Inhabited

/-- Does the rule set accept the lend? The declaration refuses a
reference out of a departing wrapper whose type is not declared to
lend. -/
def Rule.accepts (p : Program) (claims : Program.Claims) : Rule → Lend → Bool
  | .refusal, l => !refuses p l.target l.argument l.held
  | .declaration, l => !l.held.departing || declared claims l.wrapper
  | .both, l => !refuses p l.target l.argument l.held && (!l.held.departing || declared claims l.wrapper)

namespace Proxy

open Pointers Warrant

def cint : Ty := .const int
def cUnit : Ty := .named "Unit"
def cT : Ty := .named "T"
def cS : Ty := .named "S"
def cSelf : Ty := .named "Self"
def cU : Ty := .named "U"

/-- The classes of `Warrant`, and:
`struct Unit {};`
`struct T {}; struct S { S() = default; S(const T&); int v; };`
`struct Self { operator int&() { return v; } int v; };`
`Handle` with `operator int&() const { return *p; }`, as
`reference_wrapper<int>` has.
`union U { int i; short s; };`
`const int* keep(const int& a) { return &a; }`
`int* local() { int x = 7; return &x; }`
`int use(int* r) { return *r; }` -/
def model : Model :=
  { Warrant.model with
      program := Warrant.model.program ++
        [ .class "Unit", .class "T", .class "S", .member cS { name := "v", ty := int }
        , .special cS { kind := .defaultCtor }, .converting cS (.constructor (.lref (.const cT)))
        , .class "Self", .member cSelf { name := "v", ty := int }, .converting cSelf (.function (.lref int))
        , .converting cHandle (.function (.lref int)) ]
      unions := [("U", [{ name := "i", ty := int }, { name := "s", ty := .named "short" }])]
      functions := Warrant.model.functions ++
        [ { name := "keep", refParams := [("a", .lref cint)], body := [.useRef "p" "a"], ret := some "p" }
        , { name := "local", body := [.var "x" int (.scalar 7), .addr "q" "x"], ret := some "q" }
        , { name := "use", params := [("r", int)], body := [.read "v" "r"] } ] }

/-- The claims of the cases: `Handle` is declared to lend, and it does
(`Warrant.handle_keeps_the_warrant`). Nothing else is. -/
def claims : Program.Claims := [(warrant, [cHandle])]

def accepts (r : Rule) (l : Lend) : Bool := r.accepts model.program claims l

def reaches (l : Lend) : Bool := hazard model l.trace

/-! ## Accepted, and the hazard -/

/-- `optional<int&> h; { optional<int> b{7}; h = b; } use(*h);` -/
def ownerBlockEnds : Lend :=
  { target := .lref int, wrapper := cBox, argument := int, held := .lvalue
    trace := [.beginBlock, .var "b" cBox (.braces [7]), .addr "b_" "b", .member "h" "b_" 0, .endBlock, .read "v" "h"] }

/-- `expected<int, short> u{7}; optional<int&> h = u; u = unexpected(1); use(*h);`
The owner is alive and holds its other alternative. -/
def alternativeChanges : Lend :=
  { target := .lref int, wrapper := cU, argument := int, held := .lvalue
    trace := [.var "u" cU .value, .addr "u_" "u", .member "h" "u_" 0, .member "e" "u_" 1, .write "e" 1,
              .read "v" "h"] }

/-- `optional<const int&> keep(const int& a) { return a; }` and
`auto h = keep(7); use(*h);`. Inside `keep` the source is an lvalue. -/
def constRefParameter : Lend :=
  { target := .lref cint, wrapper := int, argument := int, held := .constLvalue
    trace := [.call (some "h") "keep" [] [.prvalue int (.scalar 7)], .endFullExpression, .read "v" "h"] }

/-- `optional<int&> local() { int x = 7; return x; }` and
`optional<int&> h = local(); use(*h);`. The source is an rvalue handle,
declared to lend, and its template argument is `int&`. -/
def valueResultHandle : Lend :=
  { target := .lref int, wrapper := cHandle, argument := .lref int, held := .rvalue
    trace := [.call (some "h") "local" [], .read "v" "h"] }

/-- The lends the refusal test accepts that reach the hazard. -/
def acceptedHazards : List Lend := [ownerBlockEnds, alternativeChanges, constRefParameter, valueResultHandle]

/-! ## Refused, and no hazard -/

/-- `use(optional<const int&>(optional<int>{7}));`: a loan to a
parameter from a temporary, read within the call. -/
def loanToParameter : Lend :=
  { target := .lref cint, wrapper := cBox, argument := int, held := .rvalue
    trace := [.temporary "t" cBox (.braces [7]), .member "h" "t" 0, .call none "use" ["h"], .endFullExpression] }

/-- `variant<const Unit&, int&>` from an rvalue `variant<Unit, int>`
holding the unit: a handle to an object with no value, never read. -/
def lentUnit : Lend :=
  { target := .lref (.const cUnit), wrapper := cBox, argument := cUnit, held := .rvalue
    trace := [.temporary "t" cUnit, .endFullExpression] }

/-- The lends the refusal test refuses that are free of the hazard. -/
def refusedSafe : List Lend := [loanToParameter, lentUnit]

/-! ## The argument and the accessor -/

/-- `optional<const int&> h = optional<int>{7}; use(*h);`: an owner on
its way out, and the handle outlives it. -/
def rvalueOwner : Lend :=
  { target := .lref cint, wrapper := cBox, argument := int, held := .rvalue
    trace := [.temporary "t" cBox (.braces [7]), .member "h" "t" 0, .endFullExpression, .read "v" "h"] }

/-! ## The blind spot -/

/-- `optional<int&> h = optional<Self>{...}; use(*h);`: the conversion
returns a reference into the temporary. -/
def convertsIntoItself : Lend :=
  { target := .lref int, wrapper := cBox, argument := cSelf, held := .rvalue
    trace := [.temporary "t" cSelf (.braces [7]), .member "h" "t" 0, .endFullExpression, .read "v" "h"] }

/-- `optional<int&> h = optional<Handle>{Handle{x}}; use(*h);`: the
conversion returns a reference to what the handle refers to, which is
elsewhere. -/
def convertsToReferent : Lend :=
  { target := .lref int, wrapper := cBox, argument := cHandle, held := .rvalue
    trace := fresh "x" 7 ++ [.temporary "t" cHandle .value, .member "tp" "t" 0, .storePtr "tp" "x", .loadPtr "h" "tp",
                             .endFullExpression, .read "v" "h"] }

/-- `T t; optional<const S&> h = optional<T&>(t); use(*h);` with
`S(const T&)`: the source is an lvalue and the binding converts, so the
handle refers to the temporary `S`. The trace spells the conversion as
the temporary it makes. -/
def convertsToTemporary : Lend :=
  { target := .lref (.const cS), wrapper := cBox, argument := cT, held := .lvalue
    trace := [.var "t" cT .value, .temporary "s" cS .value, .member "h" "s" 0, .write "h" 7, .endFullExpression,
              .read "v" "h"] }

/-! ## The theorems -/

/-- The refusal test accepts each, and so does the declaration: three
are lends from an lvalue, which it does not look at, and the fourth is
from a type declared to lend. -/
theorem accepted_hazards_accepted :
    acceptedHazards.all (accepts .refusal) = true ∧ acceptedHazards.all (accepts .declaration) = true := by
  decide +kernel

/-- Each reaches the hazard. -/
theorem accepted_hazards_hazard : acceptedHazards.all reaches = true := by decide +kernel

/-- The four, by what the run reports: storage released with the owner's
block; a union member that is no longer active; a temporary destroyed
at the end of the full-expression; storage released with the callee's
block. -/
theorem accepted_hazards_reasons :
    run model ownerBlockEnds.trace = .undefined .invalidPointer ∧
    run model alternativeChanges.trace = .undefined .inactiveMember ∧
    run model constRefParameter.trace = .undefined .invalidPointer ∧
    run model valueResultHandle.trace = .undefined .invalidPointer := by decide +kernel

/-- The refusal test is not sound against the hazard: it accepts a lend
that reaches it. -/
theorem proxy_not_sound : ∃ l, accepts .refusal l = true ∧ reaches l = true := ⟨ownerBlockEnds, by decide +kernel⟩

/-- The refusal test refuses each of these, and each run is defined. -/
theorem refused_safe :
    refusedSafe.all (fun l => !accepts .refusal l) = true ∧
    refusedSafe.all (fun l => (run model l.trace).isDefined) = true := by decide +kernel

/-- The refusal test is not complete: it refuses a lend that is free of
the hazard. -/
theorem proxy_not_complete : ∃ l, accepts .refusal l = false ∧ reaches l = false :=
  ⟨loanToParameter, by decide +kernel⟩

/-- The trait asked of the type the accessor yields accepts the rvalue
owner: the accessor yields `int&&`, an xvalue, and binding `const int&`
to an xvalue makes no temporary. Asked of the template argument, written
as a prvalue, it refuses. The lend reaches the hazard, so the test on
the accessor is the wrong one. -/
theorem refusal_on_argument_not_on_accessor :
    refusesOnAccessor model.program rvalueOwner.target (Read.supplied int) rvalueOwner.held = false ∧
    refuses model.program rvalueOwner.target rvalueOwner.argument rvalueOwner.held = true ∧
    reaches rvalueOwner = true := by decide +kernel

/-- The rvalue owner and the loan to a parameter are the same lend to
every rule on types: target, wrapper, argument and how it is held. One
reaches the hazard and the other is defined. No rule that reads these
four can be right about both; what differs is how long the handle is
kept, the term of the loan, and that is in no type. -/
theorem same_types_different_term :
    (rvalueOwner.target, rvalueOwner.wrapper, rvalueOwner.argument, rvalueOwner.held) =
      (loanToParameter.target, loanToParameter.wrapper, loanToParameter.argument, loanToParameter.held) ∧
    reaches rvalueOwner = true ∧ reaches loanToParameter = false := by decide +kernel

/-- The blind spot. `Self` and `Handle` both declare `operator int&()`,
and the trait answers `false` for both: the reference binds what the
conversion returns. The refusal test accepts both lends. One conversion
returns a reference into the temporary and that lend reaches the hazard;
the other returns the handle's referent and that run is defined. -/
theorem trait_cannot_tell_handle_from_self :
    model.program.referenceConstructsFromTemporary (.lref int) cSelf = .ok false ∧
    model.program.referenceConstructsFromTemporary (.lref int) cHandle = .ok false ∧
    accepts .refusal convertsIntoItself = true ∧ accepts .refusal convertsToReferent = true ∧
    reaches convertsIntoItself = true ∧ reaches convertsToReferent = false := by decide +kernel

/-- The declaration refuses both, since `optional<Self>` and
`optional<Handle>` are not declared to lend and both are on their way
out. It is right about the first and wrong about the second: the
declaration is not complete either. -/
theorem declaration_not_complete :
    accepts .declaration convertsIntoItself = false ∧ accepts .declaration convertsToReferent = false ∧
    reaches convertsToReferent = false := by decide +kernel

/-- Each rule refuses a hazard the other accepts. The refusal test
refuses the lvalue whose binding converts, which the declaration does
not look at; the declaration refuses the class that converts into
itself, which the trait cannot see. -/
theorem each_refuses_what_the_other_accepts :
    accepts .refusal convertsToTemporary = false ∧ accepts .declaration convertsToTemporary = true ∧
    reaches convertsToTemporary = true ∧
    accepts .refusal convertsIntoItself = true ∧ accepts .declaration convertsIntoItself = false ∧
    reaches convertsIntoItself = true := by decide +kernel

/-- The declaration is not sound either: it accepts a lend that reaches
the hazard. It looks only at a source on its way out. -/
theorem declaration_not_sound : ∃ l, accepts .declaration l = true ∧ reaches l = true :=
  ⟨ownerBlockEnds, by decide +kernel⟩

/-- Together the rules refuse what either refuses, and nothing more:
there is no lend the pair refuses that neither refuses alone. -/
theorem rules_together (p : Program) (c : Program.Claims) (l : Lend) :
    Rule.accepts p c .both l = false ↔
      Rule.accepts p c .refusal l = false ∨ Rule.accepts p c .declaration l = false := by
  simp only [Rule.accepts, Bool.and_eq_false_iff]

/-- So what both accept, the pair accepts: the four lends of
`proxy_not_sound` reach the hazard under both rules. Three are lends
from an lvalue. The fourth is the value result that is itself a handle:
its type is declared to lend, the declaration is true of it, and the
referent is gone all the same. The declaration says the referent's
lifetime is not the wrapper's. It does not say the referent is alive. -/
theorem both_not_sound :
    acceptedHazards.all (accepts .both) = true ∧ acceptedHazards.all reaches = true ∧
    accepts .both valueResultHandle = true ∧ declared claims valueResultHandle.wrapper = true ∧
    reaches valueResultHandle = true := by decide +kernel

/-- And together they are not complete: both refuse the loan to a
parameter and the lent unit. -/
theorem both_not_complete :
    refusedSafe.all (fun l => !accepts .refusal l && !accepts .declaration l && !reaches l) = true := by
  decide +kernel

end Proxy

end Overload.Lending
