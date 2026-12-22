-- Overload/Lending/Ledger.lean                                       -*-lean-*-
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Overload.Lending.Proxy

/-!
# A ledger of tokens, kept apart

A second checker over the lends of `Proxy`, after Lisa Lippincott,
*Balancing the Books*, C++Now 2025. It is a reading of the slides of
that talk and of nothing else, it has not been checked with its author,
and nothing outside this module and the books computed in
`Overload/Lending/LoanTerm.lean` rests on it (`docs/decisions.md#loan-ledger`).

The reading. An object has tokens for its value, its lifetime and its
storage. A token is held as a *right*, which is what an operation hands
in to change the object, cannot be duplicated and can be transferred; or
as an *immunity*, which prevents change, is not valid for asking for
one, goes back only to its issuer, and may issue further immunities. A
path whose books do not balance is an error path.

An immunity is read here as a fact, that the object keeps its value, and
not as a thing held: one immunity for a loan, and any number of handles
that name it, in no order. A copy of a handle is another name. The loan
is out until the last name is given back. A right is a capability and
has one holder. The author took this reading on 4 December 2026, over
one in which a copy was issued by the handle copied and had to go back
first.

Here the three tokens of an object move together but for one case: a
mutable loan transfers the value right and leaves lifetime and storage
with the owner. So the books are a list of objects, whose owners hold
what has not been lent, and a list of loans out.

The books are not computed from a run. A `Line` is an entry and the
operations that realize it, written side by side, and the entries say
what no operation of the machine says: that a pointer is a loan, and
when it is given back. That is the term of a loan, and this is the only
place in the model where it is stated. A rule on types is not told it
(`Proxy.same_types_different_term`); the ledger is, by hand.
`Overload/Lending/LoanTerm.lean` computes the books from the run, and
the traces booked here by hand are its check (`docs/decisions.md#loan-term`).

What comes out:

* a read-only loan balances however it is copied and passed on, as long
  as it is given back before the owner changes;
* the lends the refusal test and the declaration accept that reach the
  hazard do not balance, each for a change or a destruction with a loan
  out, and the loan to a parameter that they refuse does;
* a mutable loan that is copied does not balance, and the run is
  defined: C++ lenders do not have the exclusivity the ledger assumes.
  That is a finding about the ledger and not a defect of either.
-/

namespace Overload.Lending.Ledger

open Object Object.Machine

/-- An entry in the books. Objects and holders are named as the entry's
author names them; nothing ties a name to a name of the run. -/
inductive Entry where
  /-- An object is created: its owner holds the three rights. -/
  | own (o : String)
  /-- The owner of `o` lends it to `h`: read-only, an immunity is issued;
  mutable, the value right is transferred. -/
  | lend (o h : String) (mutable : Bool := false)
  /-- `h'` is made a copy of the holder `h`: another name for the same
  immunity. A right has no copy. -/
  | copy (h h' : String)
  /-- `h` is done. A right goes back to the owner. An immunity goes back
  when its last name is done. -/
  | giveBack (h : String)
  /-- A read through `h`. -/
  | read (h : String)
  /-- A write through `h`. -/
  | write (h : String)
  /-- The owner changes `o`: its value is replaced or its alternative
  changed. -/
  | change (o : String)
  /-- The owner destroys `o` and releases its storage. -/
  | destroy (o : String)
  deriving Repr, DecidableEq, Inhabited

/-- A loan out: the handles that name it, the object, and whether it is
the value right or an immunity. A right has one name. -/
structure Loan where
  holders : List String
  object : String
  right : Bool
  deriving Repr, DecidableEq, Inhabited

/-- The books. -/
structure Books where
  objects : List String := []
  loans : List Loan := []
  deriving Repr, DecidableEq, Inhabited

/-- Why the books do not balance. -/
inductive Imbalance where
  /-- An entry names an object nobody owns. -/
  | noObject
  /-- A read, a write, a copy or a return by something that holds
  nothing; or a loan from an owner whose value right is out. -/
  | notHeld
  /-- A right cannot be duplicated. -/
  | rightDuplicated
  /-- An immunity is not valid for asking for a change. -/
  | writeUnderImmunity
  /-- The owner changed the object with a loan out. -/
  | changeUnderLoan
  /-- The owner destroyed the object with a loan out. -/
  | destroyedUnderLoan
  /-- The path ended with a loan out. -/
  | outstanding
  deriving Repr, DecidableEq, Inhabited

namespace Books

def loanOf (b : Books) (h : String) : Option Loan := b.loans.find? (·.holders.contains h)

def lentOut (b : Books) (o : String) : Bool := b.loans.any (·.object == o)

/-- Post one entry. -/
def post (b : Books) : Entry → Except Imbalance Books
  | .own o => .ok { b with objects := o :: b.objects }
  | .lend o h mutable =>
    if !b.objects.contains o then .error .noObject
    else if b.loans.any (fun l => l.object == o && l.right) then .error (if mutable then .rightDuplicated else .notHeld)
    else .ok { b with loans := { holders := [h], object := o, right := mutable } :: b.loans }
  | .copy h h' =>
    match b.loanOf h with
    | none => .error .notHeld
    | some l =>
      if l.right then .error .rightDuplicated
      else .ok { b with loans := b.loans.map fun k => if k == l then { k with holders := h' :: k.holders } else k }
  | .giveBack h =>
    match b.loanOf h with
    | none => .error .notHeld
    | some l =>
      .ok { b with loans := b.loans.filterMap fun k =>
              if k == l then (if k.holders.length ≤ 1 then none else some { k with holders := k.holders.erase h })
              else some k }
  | .read h => if (b.loanOf h).isSome then .ok b else .error .notHeld
  | .write h =>
    match b.loanOf h with
    | none => .error .notHeld
    | some l => if l.right then .ok b else .error .writeUnderImmunity
  | .change o =>
    if !b.objects.contains o then .error .noObject
    else if b.lentOut o then .error .changeUnderLoan
    else .ok b
  | .destroy o =>
    if !b.objects.contains o then .error .noObject
    else if b.lentOut o then .error .destroyedUnderLoan
    else .ok { b with objects := b.objects.filter (· != o) }

end Books

/-- Post the entries in order and close the books: nothing may be out at
the end. -/
def audit (es : List Entry) : Except Imbalance Unit :=
  match es.foldlM Books.post {} with
  | .error e => .error e
  | .ok b => if b.loans.isEmpty then .ok () else .error .outstanding

/-- A line of a booked trace: entries, and the operations of the run
that realize them. Either may be empty. -/
structure Line where
  entries : List Entry := []
  ops : Trace := []
  deriving Repr, Inhabited

/-- A trace with its books. -/
abbrev Booked := List Line

def Booked.entries (b : Booked) : List Entry := b.flatMap (·.entries)

def Booked.trace (b : Booked) : Trace := b.flatMap (·.ops)

/-- Do the books balance? -/
def balances (b : Booked) : Bool :=
  match audit b.entries with
  | .ok _ => true
  | .error _ => false

/-- Why not, if not. -/
def imbalance (b : Booked) : Option Imbalance :=
  match audit b.entries with
  | .error e => some e
  | .ok _ => none

open Pointers Warrant Proxy

def defined (b : Booked) : Bool := (run Proxy.model b.trace).isDefined

/-! ## Read-only loans -/

/-- `int x = 7; const int* h = &x; use(*h);` -/
def lendRead : Booked :=
  [ ⟨[.own "x"], [.var "x" int (.scalar 7)]⟩, ⟨[.lend "x" "h"], [.addr "h" "x"]⟩, ⟨[.read "h"], [.read "v" "h"]⟩
  , ⟨[.giveBack "h"], []⟩ ]

/-- The handle is copied, both copies read, and the copy goes back
first. -/
def lendCopyRead : Booked :=
  [ ⟨[.own "x"], [.var "x" int (.scalar 7)]⟩, ⟨[.lend "x" "h"], [.addr "h" "x"]⟩, ⟨[.copy "h" "c"], [.addr "c" "x"]⟩
  , ⟨[.read "h"], [.read "v" "h"]⟩, ⟨[.read "c"], [.read "w" "c"]⟩, ⟨[.giveBack "c", .giveBack "h"], []⟩ ]

/-- The owner changes its value once the loan is back. -/
def lendReadThenChange : Booked :=
  [ ⟨[.own "x"], [.var "x" int (.scalar 7)]⟩, ⟨[.lend "x" "h"], [.addr "h" "x"]⟩, ⟨[.read "h"], [.read "v" "h"]⟩
  , ⟨[.giveBack "h"], []⟩, ⟨[.change "x"], [.addr "px" "x", .write "px" 8]⟩ ]

/-- `Proxy.loanToParameter`: the temporary is lent to the call, the call
reads, the loan is back when the call returns, and the temporary is
destroyed after that. -/
def loanToParameter : Booked :=
  [ ⟨[.own "t"], [.temporary "t" cBox (.braces [7])]⟩, ⟨[.lend "t" "h"], [.member "h" "t" 0]⟩
  , ⟨[.read "h", .giveBack "h"], [.call none "use" ["h"]]⟩, ⟨[.destroy "t"], [.endFullExpression]⟩ ]

/-- The read-only loans used here. -/
def readOnlyLoans : List Booked := [lendRead, lendCopyRead, lendReadThenChange, loanToParameter]

/-- The ledger balances on each, and each run is defined. -/
theorem ledger_accepts_read_only_loans :
    readOnlyLoans.all balances = true ∧ readOnlyLoans.all defined = true := by decide +kernel

/-! ## The lends the rules accept -/

/-- `Proxy.ownerBlockEnds`. -/
def ownerBlockEnds : Booked :=
  [ ⟨[.own "b"], [.beginBlock, .var "b" cBox (.braces [7])]⟩, ⟨[.lend "b" "h"], [.addr "b_" "b", .member "h" "b_" 0]⟩
  , ⟨[.destroy "b"], [.endBlock]⟩, ⟨[.read "h"], [.read "v" "h"]⟩ ]

/-- `Proxy.alternativeChanges`. -/
def alternativeChanges : Booked :=
  [ ⟨[.own "u"], [.var "u" cU .value]⟩, ⟨[.lend "u" "h"], [.addr "u_" "u", .member "h" "u_" 0]⟩
  , ⟨[.change "u"], [.member "e" "u_" 1, .write "e" 1]⟩, ⟨[.read "h"], [.read "v" "h"]⟩ ]

/-- `Proxy.constRefParameter`: the temporary is lent to the parameter,
the result is a copy of that loan, and the temporary is destroyed with
both out. -/
def constRefParameter : Booked :=
  [ ⟨[.own "t", .lend "t" "a", .copy "a" "h"], [.call (some "h") "keep" [] [.prvalue int (.scalar 7)]]⟩
  , ⟨[.destroy "t"], [.endFullExpression]⟩, ⟨[.read "h"], [.read "v" "h"]⟩ ]

/-- `Proxy.valueResultHandle`: the callee's variable is lent to the
result and destroyed with the callee's block. -/
def valueResultHandle : Booked :=
  [ ⟨[.own "x", .lend "x" "h", .destroy "x"], [.call (some "h") "local" []]⟩, ⟨[.read "h"], [.read "v" "h"]⟩ ]

/-- `Proxy.rvalueOwner`. -/
def rvalueOwner : Booked :=
  [ ⟨[.own "t"], [.temporary "t" cBox (.braces [7])]⟩, ⟨[.lend "t" "h"], [.member "h" "t" 0]⟩
  , ⟨[.destroy "t"], [.endFullExpression]⟩, ⟨[.read "h"], [.read "v" "h"]⟩ ]

/-- The booked traces are the lends of `Proxy`, operation for
operation. -/
theorem booked_are_the_lends :
    ownerBlockEnds.trace = Proxy.ownerBlockEnds.trace ∧ alternativeChanges.trace = Proxy.alternativeChanges.trace ∧
    constRefParameter.trace = Proxy.constRefParameter.trace ∧
    valueResultHandle.trace = Proxy.valueResultHandle.trace ∧ rvalueOwner.trace = Proxy.rvalueOwner.trace ∧
    loanToParameter.trace = Proxy.loanToParameter.trace := by decide +kernel

/-- A change of alternative while an immunity is out does not balance,
and it is a lend of `Proxy.proxy_not_sound`: both rules accept it and
the run reads a member that is no longer active. -/
theorem ledger_refuses_change_under_loan :
    imbalance alternativeChanges = some .changeUnderLoan ∧
    Proxy.accepts .both Proxy.alternativeChanges = true ∧ Proxy.reaches Proxy.alternativeChanges = true := by
  decide +kernel

/-- The other three lends both rules accept do not balance either: each
destroys the object with a loan out. -/
theorem ledger_refuses_destruction_under_loan :
    imbalance ownerBlockEnds = some .destroyedUnderLoan ∧ imbalance constRefParameter = some .destroyedUnderLoan ∧
    imbalance valueResultHandle = some .destroyedUnderLoan := by decide +kernel

/-- The rvalue owner and the loan to a parameter are one lend to a rule
on types. The books differ in one place, where the loan goes back: after
the temporary is destroyed, or before. That is the term of the loan, and
the ledger is the checker that is told it. -/
theorem ledger_states_the_term :
    imbalance rvalueOwner = some .destroyedUnderLoan ∧ balances loanToParameter = true ∧
    Proxy.reaches Proxy.rvalueOwner = true ∧ Proxy.reaches Proxy.loanToParameter = false := by decide +kernel

/-! ## Mutable loans -/

/-- `int* x = new int(7); optional<int&> w = *x; *w = 8;`, the loan
given back. -/
def mutableLoan : Booked :=
  [ ⟨[.own "x"], fresh "x" 7⟩, ⟨[.lend "x" "w" true], make handle "w" ++ [.call (some "r1") "get" ["w_"]]⟩
  , ⟨[.write "w"], [.write "r1" 8]⟩, ⟨[.giveBack "w"], []⟩ ]

/-- The trace of `Warrant.mutable_loan_is_shared`: the handle is copied,
the copy writes and the original reads. -/
def copiedMutableLoan : Booked :=
  [ ⟨[.own "x"], fresh "x" 7⟩, ⟨[.lend "x" "w" true], make handle "w"⟩
  , ⟨[.copy "w" "c"], make handle "c" ++ [.assign "c_" "w_"]⟩
  , ⟨[], [.call (some "r1") "get" ["w_"], .call (some "r2") "get" ["c_"]]⟩, ⟨[.write "c"], [.write "r2" 8]⟩
  , ⟨[.read "w"], [.read "v" "r1"]⟩, ⟨[.giveBack "c", .giveBack "w"], []⟩ ]

/-- One mutable loan balances. -/
theorem ledger_accepts_one_mutable_loan : balances mutableLoan = true ∧ defined mutableLoan = true := by
  decide +kernel

/-- A copied mutable loan does not balance: the copy would duplicate a
right. The run is defined, each copy meets the warrant, and the original
reads the copy's write. A finding about the ledger: C++ lenders are
copyable, and do not have the exclusivity it assumes. -/
theorem ledger_rejects_copied_mutable_loan :
    imbalance copiedMutableLoan = some .rightDuplicated ∧
    value (run Proxy.model copiedMutableLoan.trace) "v" = some (.int 8) ∧
    holdsOn handle = true := by decide +kernel

/-- Booked as read-only, the same copies balance until one writes. The
ledger has no entry for what `optional<T&>` is: shared, and mutable. -/
theorem shared_mutable_has_no_entry :
    imbalance (copiedMutableLoan.map fun l =>
      { l with entries := l.entries.map fun e => match e with | .lend o h _ => .lend o h false | e => e }) =
      some .writeUnderImmunity := by decide +kernel

/-- A read-only handle is copied, the original is given back first, and
the copy reads. -/
def copiedImmunity : Booked :=
  [ ⟨[.own "x"], [.var "x" int (.scalar 7)]⟩, ⟨[.lend "x" "h"], [.addr "h" "x"]⟩
  , ⟨[.copy "h" "c"], [.addr "c" "x"]⟩, ⟨[.giveBack "h"], []⟩, ⟨[.read "c"], [.read "w" "c"]⟩
  , ⟨[.giveBack "c"], []⟩ ]

/-- A copied immunity is one loan with two names. The original is given
back first, the copy still reads, and the books balance; the run is
defined. The warrant says a copy is as good as the original, and here
the ledger agrees. -/
theorem copied_immunity_is_one_loan : balances copiedImmunity = true ∧ defined copiedImmunity = true := by
  decide +kernel

/-- And the loan is out while any name is: the owner changes the object
after the original is given back and before the copy is. -/
theorem loan_is_out_until_the_last_name :
    imbalance [⟨[.own "x", .lend "x" "h", .copy "h" "c", .giveBack "h", .change "x", .giveBack "c"], []⟩] =
      some .changeUnderLoan := by decide +kernel

end Overload.Lending.Ledger
