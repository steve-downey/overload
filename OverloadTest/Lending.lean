-- OverloadTest/Lending.lean                                          -*-lean-*-
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Overload.Lending

/-! `#guard` tests for the lending side. -/

namespace OverloadTest.Lending

open Overload Overload.Object Overload.Lending Overload.Lending.Warrant

private def int : Ty := .named "int"

-- The read the language supplies, spelled out for the three kinds of member.
#guard (Read.supplied int).lvalue == .lref int && (Read.supplied int).constLvalue == .lref (.const int)
#guard (Read.supplied int).rvalue == .rref int && (Read.supplied int).constRvalue == .rref (.const int)
#guard Read.supplied (.lref int) == Read.handle int
#guard Read.supplied (.rref int) == Read.handle int
#guard Read.supplied (.lref (.const int)) == Read.handle (.const int)
-- A const member moves as a copy: an rvalue holder yields `const T&&`, which gives nothing.
#guard !(Read.supplied (.const int)).gives && !(Read.supplied (.const int)).readsLvalue
-- Each way a hold ends, for each wrapper.
#guard [End.destroyed, .assigned, .movedFrom].map (outlivesOn handle) == [true, true, true]
#guard [End.destroyed, .assigned, .movedFrom].map (outlivesOn owner) == [false, true, true]
#guard [End.destroyed, .assigned, .movedFrom].map (outlivesOn box) == [false, false, false]
-- A claim is for one type.
#guard declared [(warrant, [Pointers.cHandle])] Pointers.cHandle && !declared [(warrant, [Pointers.cHandle])] cBox

-- The type the refusal test asks about, for an owned and a lent argument.
#guard [Held.lvalue, .constLvalue, .rvalue, .constRvalue].map (tested int) ==
  [.lref int, .lref (.const int), int, .const int]
#guard [Held.lvalue, .constLvalue, .rvalue, .constRvalue].map (tested (.lref int)) ==
  [.lref int, .lref int, .lref int, .lref int]
-- An owner is refused on its way out and not otherwise; a handle never.
#guard [Held.lvalue, .constLvalue, .rvalue, .constRvalue].map (refuses Proxy.model.program (.lref (.const int)) int) ==
  [false, false, true, true]
#guard [Held.lvalue, .constLvalue, .rvalue, .constRvalue].map
  (refuses Proxy.model.program (.lref (.const int)) (.lref int)) == [false, false, false, false]
-- Asked of the accessor's type, the trait refuses nothing.
#guard [Held.lvalue, .constLvalue, .rvalue, .constRvalue].map
  (refusesOnAccessor Proxy.model.program (.lref (.const int)) (Read.supplied int)) == [false, false, false, false]
-- Each lend under each rule, and whether it reaches the hazard.
#guard [Proxy.ownerBlockEnds, Proxy.alternativeChanges, Proxy.constRefParameter, Proxy.valueResultHandle,
    Proxy.loanToParameter, Proxy.lentUnit, Proxy.rvalueOwner, Proxy.convertsIntoItself, Proxy.convertsToReferent,
    Proxy.convertsToTemporary].map (fun l => (Proxy.accepts .refusal l, Proxy.accepts .declaration l, Proxy.reaches l)) ==
  [(true, true, true), (true, true, true), (true, true, true), (true, true, true), (false, false, false),
   (false, false, false), (false, false, true), (true, false, true), (true, false, false), (false, true, true)]
-- The handle's referent is read after the temporary handle is gone.
#guard Pointers.value (Object.Machine.run Proxy.model Proxy.convertsToReferent.trace) "v" == some (.int 7)

-- The ledger, entry by entry.
#guard Ledger.audit [.own "x", .lend "x" "h", .read "h", .giveBack "h", .destroy "x"] matches .ok ()
#guard Ledger.audit [.own "x", .lend "x" "h"] matches .error .outstanding
#guard Ledger.audit [.lend "x" "h"] matches .error .noObject
#guard Ledger.audit [.own "x", .read "h"] matches .error .notHeld
#guard Ledger.audit [.own "x", .lend "x" "h", .write "h"] matches .error .writeUnderImmunity
#guard Ledger.audit [.own "x", .lend "x" "h" true, .write "h", .giveBack "h"] matches .ok ()
#guard Ledger.audit [.own "x", .lend "x" "h" true, .lend "x" "g" true] matches .error .rightDuplicated
-- With the value right out, the owner has nothing to issue an immunity from.
#guard Ledger.audit [.own "x", .lend "x" "h" true, .lend "x" "g"] matches .error .notHeld
#guard Ledger.audit [.own "x", .lend "x" "h", .lend "x" "g", .giveBack "h", .giveBack "g"] matches .ok ()
-- A copied immunity is one loan: its names go back in any order, and it is out until the last does.
#guard Ledger.audit [.own "x", .lend "x" "h", .copy "h" "c", .copy "c" "d", .giveBack "d", .giveBack "c",
  .giveBack "h"] matches .ok ()
#guard Ledger.audit [.own "x", .lend "x" "h", .copy "h" "c", .copy "c" "d", .giveBack "h", .giveBack "c",
  .giveBack "d"] matches .ok ()
#guard Ledger.audit [.own "x", .lend "x" "h", .copy "h" "c", .giveBack "h"] matches .error .outstanding
#guard Ledger.audit [.own "x", .lend "x" "h", .copy "h" "c", .giveBack "h", .read "h"] matches .error .notHeld
-- Each booked trace, and whether its run is defined.
#guard [Ledger.ownerBlockEnds, Ledger.alternativeChanges, Ledger.constRefParameter, Ledger.valueResultHandle,
    Ledger.rvalueOwner, Ledger.loanToParameter, Ledger.mutableLoan, Ledger.copiedMutableLoan].map
    (fun b => (Ledger.balances b, Ledger.defined b)) ==
  [(false, false), (false, false), (false, false), (false, false), (false, false), (true, true), (true, true),
   (false, true)]
-- The derived books: a name of a binding and of a pointer name, and a pointer name past its last use.
#guard Ledger.derive Temporaries.model [] []
    (Ledger.acts (Temporaries.x1 ++ [.ref "r" (.lref (.const int)) (.lvalue "px")])) ==
  [.own "#0", .lend "#0" "r", .giveBack "r", .destroy "#0"]
#guard Ledger.derive Proxy.model Proxy.claims [("h", .const int)] (Ledger.acts Ledger.lendRead.trace) ==
  [.own "#0", .lend "#0" "h", .read "h", .giveBack "h", .destroy "#0"]
-- Two names with one pointer value are one loan; read-only when the pointee is const.
#guard (Ledger.gather [{ holder := .name "h", target := 1, referent := 0, mutable := false },
    { holder := .name "c", target := 1, referent := 0, mutable := false },
    { holder := .name "w", target := 2, referent := 0, mutable := true }]) ==
  [{ holders := ["h", "c"], object := "#0", right := false }, { holders := ["w"], object := "#0", right := true }]
-- Unclaimed, the handle is no name, and its run books no loan.
#guard (Ledger.derive Proxy.model [] [] (Ledger.acts Ledger.mutableLoan.trace)).all fun
  | .lend .. | .copy .. => false
  | _ => true

-- The resource books, entry by entry. A name alone is taken, copied and given back in any order.
#guard Resource.audit [.resource "r", .name "r" "h", .copyName "h" "c", .drop "h", .drop "c", .finish "r"] matches .ok ()
#guard Resource.audit [.name "r" "h"] matches .error .noResource
#guard Resource.audit [.resource "r", .name "r" "h"] matches .error .outstanding
#guard Resource.audit [.resource "r", .name "r" "h", .name "r" "h"] matches .error .alreadyNamed
#guard Resource.audit [.resource "r", .name "r" "h", .finish "r"] matches .error .endedWhileNamed
-- A debt needs a name to be issued and to be settled, has one holder, and is out until it is settled.
#guard Resource.audit [.resource "r", .issue "h" "d"] matches .error .notNamed
#guard Resource.audit [.resource "r", .name "r" "h", .issue "h" "d", .issue "h" "d"] matches .error .debtDuplicated
#guard Resource.audit [.resource "r", .name "r" "h", .issue "h" "d", .discharge "h" "d", .drop "h"] matches .ok ()
#guard Resource.audit [.resource "r", .name "r" "h", .issue "h" "d", .discharge "c" "d"] matches .error .notHeld
#guard Resource.audit [.resource "r", .name "r" "h", .issue "h" "d", .hand "d" "c", .discharge "c" "d"] matches
  .error .notNamed
#guard Resource.audit [.resource "r", .name "r" "h", .issue "h" "d", .drop "h"] matches .error .strandedDebt
#guard Resource.audit [.resource "r", .name "r" "h", .issue "h" "d", .finish "r"] matches .error .endedWhileOwed
-- The arena's value given, and used while the arena is still there: the term is where `finish` is written.
#guard Resource.balances ([.resource "arena", .name "arena" "s", .issue "s" "block"] ++
  Resource.give "s" "out" ["block"] ++ [.drop "s", .discharge "out" "block", .drop "out", .finish "arena"])
-- Each booked trace.
#guard [Resource.arenaGiven, Resource.arenaCopied, Resource.senderLeaves, Resource.senderRuns, Resource.loopEndsOwed,
    Resource.operationEndsOwing, Resource.assignKeeps, Resource.assignTakes "b-kind", Resource.assignTakes "a-kind",
    Resource.assignRebinds, Resource.rebindsOwing, Resource.schedulerRebinds].map Resource.imbalance ==
  [some .endedWhileOwed, none, some .endedWhileNamed, none, some .endedWhileOwed, some .strandedDebt, none,
   some .wrongResource, none, none, some .strandedDebt, none]

end OverloadTest.Lending
