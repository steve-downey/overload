-- Overload/Lending/Warrant.lean                                      -*-lean-*-
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Overload.Lending.Owning
import Overload.Models

/-!
# What a lender warrants

A wrapper lends when what is read from it belongs to someone else. To
warrant is to certify a fact, with the fault on the certifier when it is
false. Three facts:

- the referent's lifetime is not the wrapper's: a reference read from
  the wrapper is good after the wrapper is destroyed, moved from or
  assigned to;
- a copy is as good as the original: a copy of the wrapper reads the
  same object;
- an rvalue reads as an lvalue: the read gives nothing away.

The second and third are checked here, on a run and on the read's type.
The first is a statement about every run of every program that uses the
type. For a class of the model it is checked on the runs given. For a
type the model does not define it is `Lending.warrant`, a semantic
requirement in the sense of [res.on.requirements]: nothing decides it,
a declaration claims it, and a consumer is correct given the claim. That
is the allocation of fault. When the claim is false the consumer's run
goes wrong and the consumer did nothing the claim did not license.

Not warranted, and so not here: that the referent is alive, that the
wrapper is the only one reading it, and that it will not be written.
-/

namespace Overload.Lending

open Object Object.Machine

/-! ## The read -/

/-- What an accessor yields for each qualification of the wrapper: the
type of `*w` for `W&`, `const W&`, `W&&` and `const W&&`. The object
model has no expressions, so this is data. -/
structure Read where
  lvalue : Ty
  constLvalue : Ty
  rvalue : Ty
  constRvalue : Ty
  deriving Repr, DecidableEq, Inhabited

namespace Read

/-- The type of a class member access as a `decltype((e.m))` would give
it: an lvalue reference for an lvalue, an rvalue reference for an
xvalue. -/
@[std rule "expr.ref#8" "dcl.type.decltype#1"]
def ofAccess (holder : Cat) (holderConst : Bool) (member : Ty) : Ty :=
  let t := Reference.memberAccessType holderConst member
  match Reference.memberAccess holder member with
  | .lvalue => .lref t
  | .xvalue => .rref t
  | .prvalue => t

/-- The read the language supplies for a member: `w.m` in each
qualification of `w` ([expr.ref]/8). -/
@[std rule "expr.ref#8"]
def supplied (member : Ty) : Read :=
  { lvalue := ofAccess .lvalue false member, constLvalue := ofAccess .lvalue true member
    rvalue := ofAccess .xvalue false member, constRvalue := ofAccess .xvalue true member }

/-- The read a handle's author writes: `T&` from every qualification, as
`optional<T&>::operator*` is declared. -/
def handle (t : Ty) : Read := { lvalue := .lref t, constLvalue := .lref t, rvalue := .lref t, constRvalue := .lref t }

/-- The third fact: an rvalue wrapper reads as an lvalue. -/
def readsLvalue (r : Read) : Bool :=
  (match r.rvalue with | .lref _ => true | _ => false) && (match r.constRvalue with | .lref _ => true | _ => false)

/-- Does the read give: is the result for an rvalue wrapper an rvalue
reference to non-const, which a move constructor accepts? -/
def gives (r : Read) : Bool :=
  match r.rvalue with
  | .rref t => !t.isConst
  | _ => false

end Read

/-- A member that is an object gives from an rvalue holder and does not
read as an lvalue there: the owned alternative. -/
theorem supplied_object_gives (t : Ty) (hr : t.isRef = false) (hc : t.isConst = false) :
    (Read.supplied t).gives = true ∧ (Read.supplied t).readsLvalue = false := by
  simp [Read.supplied, Read.ofAccess, Read.gives, Read.readsLvalue, Reference.memberAccess,
    Reference.memberAccessType, hr, hc]

/-- A member of lvalue reference type reads as an lvalue from every
holder and never gives: the lent alternative. The language supplies the
third fact of the warrant for it. -/
theorem supplied_reference_reads_lvalue (t : Ty) :
    (Read.supplied (.lref t)).readsLvalue = true ∧ (Read.supplied (.lref t)).gives = false ∧
    Read.supplied (.lref t) = Read.handle t := by
  simp [Read.supplied, Read.ofAccess, Read.gives, Read.readsLvalue, Read.handle, Reference.memberAccess,
    Reference.memberAccessType, Ty.isRef, Ty.referred]

/-- So does a member of rvalue reference type. A wrapper that holds
`X&&` cannot be made to give by the read the language supplies. -/
theorem supplied_rvalue_reference_reads_lvalue (t : Ty) :
    (Read.supplied (.rref t)).readsLvalue = true ∧ (Read.supplied (.rref t)).gives = false := by
  simp [Read.supplied, Read.ofAccess, Read.gives, Read.readsLvalue, Reference.memberAccess,
    Reference.memberAccessType, Ty.isRef, Ty.referred]

/-- A handle's read is the same in all four qualifications: asking the
accessor of a lender, the answer does not depend on how the lender was
held. -/
theorem handle_read_ignores_qualification (t : Ty) :
    (Read.handle t).lvalue = (Read.handle t).rvalue ∧ (Read.handle t).constLvalue = (Read.handle t).constRvalue ∧
    (Read.handle t).readsLvalue = true := by
  simp [Read.handle, Read.readsLvalue]

/-! ## The warrant -/

/-- The first fact, which nothing decides: the referent's lifetime is
not the wrapper's. -/
@[std rule "res.on.requirements#1"]
def warrant : Semantic :=
  { slug := "lending-warrant"
    statement := "a reference read from an object of the type is not invalidated by destroying the object, moving from it or assigning to it; a copy of the object reads the same referent; and an rvalue of the type reads as an lvalue" }

/-- Is the type declared to lend: does the case claim the warrant for
it? This is what `enable_borrowed_range` says. It is asked of the type
alone, for its one read, and has to be true in every state of the type.
A reference template argument is not a declaration: it is what the
type's own constructors test (`decisions.md#lending-declaration`). -/
def declared (claims : Program.Claims) (w : Ty) : Bool := claims.contains (warrant, [w])

/-! ## The wrappers of the model -/

/-- A wrapper as a run sees it: its class, the function that reads it,
and the type of that read. -/
structure Wrapper where
  ty : Ty
  get : String
  read : Read
  deriving Repr, DecidableEq, Inhabited

namespace Warrant

open Pointers

def cBox : Ty := .named "Box"

/-- The classes of `Pointers`, with their reads, and one that holds its
value: `struct Box { int v; };`.
`int& get(Handle* w) { return *w->p; }`, the same for `Owner`, and
`int& getBox(Box* w) { return w->v; }`. -/
def model : Model :=
  { Pointers.model with
      program := Pointers.model.program ++ [ .class "Box", .member cBox { name := "v", ty := int } ]
      functions := Pointers.model.functions ++
        [ { name := "get", params := [("w", cHandle)], body := [.member "pp" "w" 0, .loadPtr "q" "pp"], ret := some "q" }
        , { name := "getOwner", params := [("w", cOwner)], body := [.member "pp" "w" 0, .loadPtr "q" "pp"]
            ret := some "q" }
        , { name := "getBox", params := [("w", cBox)], body := [.member "q" "w" 0], ret := some "q" } ] }

/-- `optional<int&>` without the flag: a pointer and a read that is
`int&` however the handle is held. -/
def handle : Wrapper := { ty := cHandle, get := "get", read := Read.handle int }

/-- The `unique_ptr` shape with the handle's read. Marked as lending, it
is the false claim. -/
def owner : Wrapper := { ty := cOwner, get := "getOwner", read := Read.handle int }

/-- A wrapper that holds its value, read as the language reads a
member. -/
def box : Wrapper := { ty := cBox, get := "getBox", read := Read.supplied int }

/-- A wrapper `name` of the kind `w`, in the block now open: one that
refers holds `x`, and the box holds 7. `&name` is in `name ++ "_"`. -/
def make (w : Wrapper) (name : String) : Trace :=
  if w.ty == cBox then [.var name cBox (.braces [7]), .addr (name ++ "_") name]
  else holding w.ty name "x"

/-- How a wrapper's hold on what it read can end. -/
inductive End where
  /-- Its block ends: it is destroyed. -/
  | destroyed
  /-- It is assigned from another wrapper, holding another object. -/
  | assigned
  /-- It is moved from: for a class that refers, its pointer is nulled. -/
  | movedFrom
  deriving Repr, DecidableEq, Inhabited

/-- The operations that end a wrapper `w` named `"w"` in the way given. -/
def ending (w : Wrapper) : End → Trace
  | .destroyed => [.endBlock]
  | .assigned =>
    (if w.ty == cBox then [.var "o" cBox (.braces [9]), .addr "o_" "o"]
     else fresh "y" 9 ++ [.var "o" w.ty .value, .addr "o_" "o", .member "o_p" "o_" 0, .storePtr "o_p" "y"]) ++
    [.assign "w_" "o_"]
  | .movedFrom =>
    if w.ty == cBox then [.write "r" 0] else [.member "w_p2" "w_" 0, .nullPtr "n" int, .storePtr "w_p2" "n"]

/-- The consumer: it reads from a wrapper, the wrapper's hold ends, and
it uses what it read. `auto& r = *w; ...; use(r);` -/
def keeps (w : Wrapper) (e : End) : Trace :=
  fresh "x" 7 ++ [.beginBlock] ++ make w "w" ++ [.call (some "r") w.get ["w_"]] ++ ending w e ++ [.read "v" "r"]

/-- The first fact on one run: the consumer's use is defined and reads
what was there. -/
def outlivesOn (w : Wrapper) (e : End) : Bool :=
  (run model (keeps w e)).state?.bind (·.val? "v") == some (.int 7)

/-- The second fact on one run: a copy of the wrapper reads the same
object. -/
def copyAgreesOn (w : Wrapper) : Bool :=
  ((run model (fresh "x" 7 ++ make w "w" ++ make w "c" ++
    [.assign "c_" "w_", .call (some "r1") w.get ["w_"], .call (some "r2") w.get ["c_"]])).state?.map fun s =>
    (s.ptr? "r1").isSome && s.ptr? "r1" == s.ptr? "r2") == some true

/-- The three facts, the first on the three ways a hold ends. -/
def holdsOn (w : Wrapper) : Bool :=
  [End.destroyed, .assigned, .movedFrom].all (outlivesOn w) && copyAgreesOn w && w.read.readsLvalue

/-- The handle keeps all three: what it read survives its destruction,
an assignment to it and a move from it; a copy reads the same object;
and its read is an lvalue from an rvalue. -/
theorem handle_keeps_the_warrant : holdsOn handle = true := by decide

/-- The owner breaks the first on every count that destroys or
replaces: its destructor reaches the referent, and so does its being
overwritten by a copy of another. The facts about copies and the read's
type hold for it, which is why the first has to be declared: nothing
that can be observed of the type tells the two apart. -/
theorem owner_breaks_the_first_fact :
    outlivesOn owner .destroyed = false ∧ copyAgreesOn owner = true ∧ owner.read.readsLvalue = true ∧
    owner.read = handle.read := by decide

/-- A wrapper that holds its value keeps none of the three. -/
theorem box_warrants_nothing :
    outlivesOn box .destroyed = false ∧ outlivesOn box .movedFrom = false ∧ copyAgreesOn box = false ∧
    box.read.readsLvalue = false := by decide

/-- A copy of a handle is the same loan, mutable or not: a write through
the copy is read through the original. The warrant says a copy is as
good, and it never said the loan is exclusive. -/
theorem mutable_loan_is_shared :
    ((run model (fresh "x" 7 ++ make handle "w" ++ make handle "c" ++
      [.assign "c_" "w_", .call (some "r1") "get" ["w_"], .call (some "r2") "get" ["c_"], .write "r2" 8,
       .read "v" "r1"])).state?.bind (·.val? "v")) = some (.int 8) := by decide

/-! ## Where the fault lies -/

/-- A rule for the consumer that keeps what it read: it may, when the
wrapper's type is declared to lend. -/
def mayKeep (claims : Program.Claims) (w : Wrapper) : Bool := declared claims w.ty

/-- The consumer, the handle, and a true claim: the rule accepts and the
run is defined. -/
theorem consumer_safe_under_warrant :
    mayKeep [(warrant, [cHandle])] handle = true ∧ (run model (keeps handle .destroyed)).isDefined = true := by
  decide +kernel

/-- The same consumer, the owner, and a false claim: the rule accepts,
on the claim, and the run reads through a pointer to released storage.
The consumer's trace is the handle's, operation for operation, but for
the name of the read. What differs is the claim, and the fault is
there. -/
theorem false_warrant_is_the_fault :
    mayKeep [(warrant, [cOwner])] owner = true ∧
    run model (keeps owner .destroyed) = .undefined .invalidPointer ∧
    (keeps owner .destroyed).length = (keeps handle .destroyed).length := by decide +kernel

/-- Without the claim the rule refuses the consumer, for the owner and
for the handle alike: a type is not taken to lend on what can be seen of
it. -/
theorem unclaimed_is_refused : mayKeep [] owner = false ∧ mayKeep [] handle = false := by decide +kernel

end Warrant

end Overload.Lending
