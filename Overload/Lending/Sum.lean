-- Overload/Lending/Sum.lean                                          -*-lean-*-
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Overload.Lending.Warrant

/-!
# A sum declares only what every alternative keeps

A lending declaration is made by a type, for its principal read, and it
has to be true in every state of the type. A sum whose read can yield a
lent alternative or an owned one cannot make it truly: which alternative
is held is a fact of the state, and the first fact of the warrant fails
in the state that holds the owned one. So a read over several
alternatives lends only when all of them are lent.

`Sum.sum` is the model's two-alternative sum, `variant<int&, int>` with
the owned `int` held on the heap so that both alternatives are reached
through one pointer: a tag and a pointer, and a destructor that deletes
the pointee when the tag says the alternative is owned. Its read gives
`int&` from every qualification, as a handle's does. The destructor
needs `Op.ifZero`, the conditional that came in for `shared_ptr`.

The facts are checked alternative by alternative. The lent state keeps
the first; the owned state breaks it on the same trace but for the tag.
`Warrant.declared` asks of the type alone, so a claim for `Sum` is a
claim for both states, and it is false.

Out of the fragment: assignment and the move between alternatives, the
copy of an owned alternative, and a sum of more than two. Nothing here
is a rule of the Standard; the sum is a definition.
-/

namespace Overload.Lending.Sum

open Object Object.Machine Pointers

/-- The sum: `struct Sum { int tag; int* p; ~Sum() { if (tag == 0) delete p; } };`,
with tag 0 for the owned alternative and 1 for the lent one. -/
def sum : Ty := .named "Sum"

/-- The classes of `Warrant.model`, and `Sum` with its destructor and its
read, `int& getSum(Sum* w) { return *w->p; }`. -/
def model : Model :=
  { Warrant.model with
      program := Warrant.model.program ++
        [ .class "Sum", .special sum { kind := .dtor }, .member sum { name := "tag", ty := int }
        , .member sum { name := "p", ty := pint } ]
      dtors := Warrant.model.dtors ++
        [ { cls := sum
            body := [.member "pt" "this" 0, .read "t" "pt", .member "pp" "this" 1, .loadPtr "q" "pp",
                     .ifZero "t" (.delete "q")] } ]
      functions := Warrant.model.functions ++
        [ { name := "getSum", params := [("w", sum)], body := [.member "wp" "w" 1, .loadPtr "q" "wp"]
            ret := some "q" } ] }

/-- Which alternative the sum holds. -/
inductive Alt where
  /-- The `int&`: the sum refers to an object someone else owns. -/
  | lent
  /-- The `int`: the sum owns it. -/
  | owned
  deriving Repr, DecidableEq, Inhabited

/-- The tag of an alternative. -/
def Alt.tag : Alt → Int
  | .owned => 0
  | .lent => 1

/-- `Sum name{}; name.tag = a.tag; name.p = x;`, in the block now open,
leaving `&name` in `name ++ "_"`. -/
def holder (a : Alt) (name x : String) : Trace :=
  [.var name sum .value, .addr (name ++ "_") name, .member (name ++ "_t") (name ++ "_") 0,
   .write (name ++ "_t") a.tag, .member (name ++ "_p") (name ++ "_") 1, .storePtr (name ++ "_p") x]

/-- The sum as the warrant sees it: one read, `int&` in every
qualification. -/
def wrapper : Wrapper := { ty := sum, get := "getSum", read := Read.handle int }

/-- The consumer of `Warrant.keeps` on a sum holding the alternative
given: it reads, the sum's block ends, and it uses what it read. -/
def keeps (a : Alt) : Trace :=
  fresh "x" 7 ++ [.beginBlock] ++ holder a "w" "x" ++ [.call (some "r") wrapper.get ["w_"], .endBlock, .read "v" "r"]

/-- The first fact on one run, in one state of the sum. -/
def outlivesOn (a : Alt) : Bool := (run model (keeps a)).state?.bind (·.val? "v") == some (.int 7)

/-- The state after the sum `w` holds the alternative given, onto
`int* x = new int(7)`, with `w` and the `int`. -/
def held (a : Alt) : Option (State × ObjId × ObjId) :=
  (run model (fresh "x" 7 ++ holder a "w" "x")).state?.bind fun s =>
    (s.name? "w").bind fun w =>
      (s.ptr? "x").bind fun p => match p.loc with | .object x => some (s, w, x) | _ => none

/-- Owning follows the state. The same sum owns the `int` when it holds
the owned alternative and does not when it holds the lent one: what the
destructor destroys depends on the tag, and so does the first fact. -/
theorem owning_follows_the_alternative :
    ((held .owned).map fun (s, w, x) => owns model s w x) = some true ∧
    ((held .lent).map fun (s, w, x) => owns model s w x) = some false := by decide

/-- The facts are per alternative and the declaration is per type. In
the lent state a reference read from the sum outlives it; in the owned
state, on the same trace but for the tag, the read is through a pointer
to released storage. The read's type is the handle's in both, so the
third fact holds and cannot tell them apart. A claim of the warrant for
`Sum` is accepted by the consumer's rule, which asks of the type alone,
and the consumer's run is undefined: the claim is false, and the fault
is the claim's. So a sum with one lent and one owned alternative
declares nothing. -/
theorem mixed_sum_cannot_declare :
    outlivesOn .lent = true ∧ outlivesOn .owned = false ∧
    run model (keeps .owned) = .undefined .invalidPointer ∧
    (keeps .lent).length = (keeps .owned).length ∧ wrapper.read.readsLvalue = true ∧
    Warrant.mayKeep [(warrant, [sum])] wrapper = true := by decide +kernel

end Overload.Lending.Sum
