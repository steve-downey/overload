-- Overload/Lending/LoanTerm.lean                                     -*-lean-*-
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Overload.Lending.Ledger
import Overload.Lending.Shared

/-!
# The term of a loan, read off the run

The ledger of `Overload/Lending/Ledger.lean` was told when each loan
goes back, by entries written beside the operations. Here the entries
are computed: `Ledger.derive` steps the machine and posts, for each
operation, the entries it realizes, and the ledger audits them
unchanged (`docs/decisions.md#loan-term`). The hand-booked traces are
the check on it. This module rests on the ledger, and so is kept apart
with it: nothing outside the two imports either.

A loan is read off a state (`Loan.of`). A *name* of a loan is a holder
and the object its pointer value points to: an object of a type claimed
to lend (`Lending.warrant`) through its pointer member, a reference
declared at block scope, a reference member, or a pointer name of the
trace that stands for a handle, as `Proxy` writes one. Names with the
same pointer value are names of one loan, which is the third reading of
`docs/decisions.md#loan-ledger` taken as a definition. A loan is a right
when the pointee type is not `const`, and an immunity when it is.

A name's hold ends when its holder is destroyed, when its pointer is
overwritten, or when it is moved from. A move is not in the state: the
moved-from handle still holds the pointer, and the machine's assignment
does not tell a move from a copy. So an operation of a booked run is an
`Act`, an operation and whether its source is an xvalue, and the machine
runs the operation alone.

The rules `derive` follows, where the run does not decide:

* A pointer name has no lifetime in the machine. Its hold ends after its
  last use in the trace, the earliest point at which the handle it
  stands for could be destroyed without changing the run, or when an
  operation binds the name again.
* A hold is not ended by its pointer becoming invalid. A pointer into
  storage that is released is still a name of the loan it was, which is
  how a destruction under a loan is seen at all.
* A read or a write through a pointer is booked to the name the pointer
  was loaded from: the handle it is, the holder whose pointer member it
  was loaded from, the reference it was taken from, or, for the result of
  a call, the first argument holding the pointer value the call returns.
  A write through a pointer loaded from no name is the owner's, and is a
  `change` of the complete object it writes.
* Within one operation the entries go: objects created, the operation's
  reads and writes, names ended, names begun, objects destroyed. A
  holder whose destruction reaches its referent, which owns it under
  `Lending.owns`, gives its name back only after that destruction.
* The run's outermost block is ended after the trace, so that what the
  trace leaves alive is destroyed and its names end.
-/

namespace Overload.Lending.Ledger

open Object Object.Machine

/-! ## A loan in a state -/

/-- What holds a name of a loan. -/
inductive Holder where
  /-- A pointer name of the trace that stands for a handle. -/
  | name (x : String)
  /-- An object of a type claimed to lend, through its pointer member. -/
  | object (o : ObjId)
  /-- A reference declared at block scope, by name and its block's depth. -/
  | ref (r : String) (depth : Nat)
  /-- A reference member of an object. -/
  | member (o : ObjId) (m : String)
  deriving Repr, DecidableEq, Inhabited

/-- An object as the derived books name it. -/
def objLabel (o : ObjId) : String := "#" ++ toString o

/-- A holder as the derived books name it. -/
def Holder.label : Holder → String
  | .name x => x
  | .object o => objLabel o
  | .ref r _ => r
  | .member o m => objLabel o ++ "." ++ m

/-- The pointer names of a trace that stand for handles, each with the
type it refers to: `("h", const int)` is `optional<const int&> h`. The
machine's pointer names have a pointee type and no declared type, so the
trace says which are handles; nothing else about the loan is told. -/
abbrev Handles := List (String × Ty)

/-- A name of a loan in a state: the holder, the object its pointer value
points to, that object's complete object, and whether the name may
write. -/
structure Name where
  holder : Holder
  target : ObjId
  referent : ObjId
  mutable : Bool
  deriving Repr, DecidableEq, Inhabited

/-- The object a pointer value points to, through transparent
replacement; none for a pointer that points to no object. -/
def pointee (s : State) : Loc → Option ObjId
  | .object o => some (s.resolve o)
  | _ => none

/-- The name a holder is, given its pointer value and its pointee type. -/
def Name.at (s : State) (holder : Holder) (l : Loc) (t : Ty) : Option Name :=
  (pointee s l).map fun o => { holder, target := o, referent := s.completeObject o, mutable := !t.isConst }

/-- Is the object one of a type claimed to lend, within its lifetime? -/
def claimedHolder (claims : Program.Claims) (s : State) (o : ObjId) : Bool :=
  s.alive o && (s.obj? o).any fun ob => declared claims ob.ty.stripConst

/-- The name an object holds through its first pointer member that holds
a pointer to an object. -/
def heldBy (s : State) (o : ObjId) : Option Name :=
  (childrenOf s o).findSome? fun c =>
    (s.obj? c).bind fun cb =>
      match cb.ty.stripConst with
      | .ptr t => (heldAt s cb.region cb.offset).bind fun l => Name.at s (.object o) l t
      | _ => none

/-- The names in a state. -/
def names (claims : Program.Claims) (hs : Handles) (s : State) : List Name :=
  hs.filterMap (fun (x, t) => (s.ptr? x).bind fun p => Name.at s (.name x) p.loc t) ++
    (List.range s.objects.length).filterMap (fun o => if claimedHolder claims s o then heldBy s o else none) ++
    (s.refs.filter (·.hidden == 0)).filterMap (fun b => Name.at s (.ref b.name b.depth) b.loc b.ty.referred) ++
    s.memberRefs.filterMap fun b =>
      if s.alive b.holder then Name.at s (.member b.holder b.name) b.loc b.ty.referred else none

/-- Names with one pointer value and one mutability are names of one
loan. -/
def gather (ns : List Name) : List Loan :=
  let keys := ns.foldl (fun ks n => if ks.contains (n.target, n.mutable) then ks else ks ++ [(n.target, n.mutable)]) []
  keys.filterMap fun (t, mu) =>
    match ns.filter (fun n => n.target == t && n.mutable == mu) with
    | [] => none
    | n :: rest => some { holders := (n :: rest).map (·.holder.label), object := objLabel n.referent, right := mu }

/-- The loans in a state, but for the holders `idle` that hold a pointer
and are not names: those moved from. -/
def Loan.of (claims : Program.Claims) (hs : Handles) (idle : List Holder := []) (s : State) : List Loan :=
  gather ((names claims hs s).filter fun n => !idle.contains n.holder)

/-! ## The books computed from a run -/

/-- An operation of a booked run, and whether its source is an xvalue:
`*dst = std::move(*src)`. The machine runs the operation alone, and an
assignment is the same either way. -/
structure Act where
  op : Op
  move : Bool := false
  deriving Repr, Inhabited

/-- A trace with no moves. -/
def acts (t : Trace) : List Act := t.map fun op => { op }

/-- `*dst = std::move(*src);` -/
def moveFrom (dst src : String) : Act := { op := .assign dst src, move := true }

/-- The pointer and reference names an initializer uses. -/
def initNames : RefInit → List String
  | .lvalue p | .xvalue p | .name p | .converted p _ | .member p _ _ => [p]
  | .prvalue _ _ => []
  | .sub e _ | .base e _ | .cast e _ | .aggregate _ _ e => initNames e

/-- The pointer and reference names an operation uses. -/
def uses : Op → List String
  | .free p | .delete p | .destroy p | .startLifetime p | .read _ p | .write p _ | .storeBytes p _ => [p]
  | .placementNew _ _ q _ | .startLifetimeAs _ _ q | .launder _ q | .cast _ _ q | .member _ q _ | .nowInit _ q
  | .loadPtr _ q | .refMember _ q _ _ | .useRef _ q | .returnList q _ _ => [q]
  | .memcpy d s _ | .assign d s | .storePtr d s => [d, s]
  | .ref _ _ i | .forRange _ _ i | .structuredBinding _ _ i _ => initNames i
  | .varRefs _ _ is _ | .newRefs _ _ is => is.flatMap (initNames ·.2)
  | .call _ _ args refs => args ++ refs.flatMap initNames
  | .addTo p _ => [p]
  | .ifZero _ op => uses op
  | _ => []

/-- The pointer name an operation binds, if it binds one. -/
def binds : Op → Option String
  | .malloc x _ | .newObject x _ _ | .placementNew x _ _ _ | .startLifetimeAs x _ _ | .launder x _ | .cast x _ _
  | .addr x _ | .member x _ _ | .nowInit x _ | .nullPtr x _ | .loadPtr x _ | .useRef x _ | .newRefs x _ _
  | .temporary x _ _ | .refMember x _ _ _ => some x
  | .call x _ _ _ => x
  | .ifZero _ op => binds op
  | _ => none

/-- The pointer name an operation writes through, if it writes. -/
def writes : Op → Option String
  | .write q _ | .storePtr q _ | .assign q _ | .memcpy q _ _ | .storeBytes q _ | .addTo q _ => some q
  | .ifZero _ op => writes op
  | _ => none

/-- What the bookkeeper keeps between operations: the state, the names
the books count, the holders that hold a pointer and are not names, and
the holder each pointer name was loaded from. A holder is idle when it
has been moved from, or is a pointer name past its last use, until its
pointer changes. -/
structure Desk where
  state : State
  held : List Name := []
  idle : List Holder := []
  prov : List (String × Holder) := []
  deriving Inhabited

/-- The object a pointer name points to. -/
def target (s : State) (q : String) : Option ObjId := (s.ptr? q).bind fun p => pointee s p.loc

/-- The holder a read or write through `q` is booked to. -/
def Desk.holderOf (d : Desk) (hs : Handles) (q : String) : Option Holder :=
  if hs.any (·.1 == q) then some (.name q) else (d.prov.find? (·.1 == q)).map (·.2)

/-- The entries an operation realizes by reading or writing. -/
def Desk.touched (d : Desk) (hs : Handles) (op : Op) : List Entry :=
  match op, writes op with
  | .read _ q, _ => (d.holderOf hs q).toList.map fun h => .read h.label
  | _, some q =>
    match d.holderOf hs q with
    | some h => [.write h.label]
    | none => (target d.state q).toList.map fun o => .change (objLabel (d.state.completeObject o))
  | _, none => []

/-- The holder a pointer name's result was loaded from, for an operation
that binds it. -/
def Desk.source (d : Desk) (claims : Program.Claims) (hs : Handles) (s' : State) : Op → Option Holder
  | .member _ q _ | .cast _ _ q | .launder _ q | .nowInit _ q => d.holderOf hs q
  | .loadPtr _ q =>
    (target d.state q).bind fun c => ((d.state.ancestors c).find? (claimedHolder claims d.state)).map .object
  | .useRef _ r => (d.state.ref? r).map fun b => .ref b.name b.depth
  | .refMember _ q m _ => (target d.state q).map fun o => .member o m
  | .call (some x) _ args _ =>
    let result := target s' x
    args.findSome? fun a =>
      let h : Option Holder :=
        match d.holderOf hs a with
        | some h => some h
        | none => (target d.state a).bind fun o => if claimedHolder claims d.state o then some (.object o) else none
      h.bind fun h => if result.isSome && (d.held.find? (·.holder == h)).map (·.target) == result then some h else none
  | _ => none

/-- Did the operation end the lifetime of the complete object `o`? -/
def endedIn (s s' : State) (o : ObjId) : Bool :=
  (s'.obj? o).any (fun ob => ob.parent.isNone && (ob.life == .ended || ob.life == .destructing)) &&
    !(s.obj? o).any (·.life == .ended)

/-- The entries one operation realizes, and the desk after it; none when
the run stops there. `rest` is the trace after it, for the last use of a
pointer name. -/
def Desk.post (m : Model) (claims : Program.Claims) (hs : Handles) (d : Desk) (a : Act) (rest : List Act) :
    List Entry × Option Desk :=
  let s := d.state
  let op := a.op
  let early := d.touched hs op
  match (runFrom m s [op]).state? with
  | none => (early, none)
  | some s' =>
    let created := ((List.range s'.objects.length).filter fun o =>
      o ≥ s.objects.length && (s'.obj? o).any (·.parent.isNone)).map fun o => Entry.own (objLabel o)
    let now := names claims hs s'
    let reading (h : Holder) : Option Name := now.find? (·.holder == h)
    let movedFrom : Option Holder :=
      match a.move, op with
      | true, .assign _ src => (target s src).bind fun o => if claimedHolder claims s o then some (.object o) else none
      | _, _ => none
    let written : List ObjId := ((writes op).bind (target s)).toList.flatMap fun c => c :: s.ancestors c
    let same (n : Name) : Bool := (reading n.holder).any fun r => r.target == n.target && r.mutable == n.mutable
    let keeps (n : Name) : Bool :=
      movedFrom != some n.holder &&
        match n.holder with
        | .name x => binds op != some x || same n
        | .object o => s'.alive o && (!written.contains o || same n)
        | .ref r depth => s'.refs.any fun b => b.name == r && b.depth == depth
        | .member o _ => s'.alive o
    let kept := d.held.filter keeps
    let gone := d.held.filter (!keeps ·)
    let owning (n : Name) : Bool :=
      match n.holder with
      | .object o => !s'.alive o && endedIn s s' n.referent && owns m s o n.referent
      | _ => false
    let idle := (d.idle ++ movedFrom.toList).filter fun h =>
      (names claims hs s |>.find? (·.holder == h)).map (·.target) == (reading h).map (·.target)
    let fresh := now.filter fun n => !kept.any (·.holder == n.holder) && !idle.contains n.holder
    let (begun, held) := fresh.foldl (fun (es, acc) n =>
      match acc.find? fun k => k.target == n.target && k.mutable == n.mutable with
      | some k => (es ++ [Entry.copy k.holder.label n.holder.label], acc ++ [n])
      | none => (es ++ [Entry.lend (objLabel n.referent) n.holder.label n.mutable], acc ++ [n])) ([], kept)
    let destroyed :=
      ((List.range s'.objects.length).reverse.filter (endedIn s s')).map fun o => Entry.destroy (objLabel o)
    let prov := match binds op with
      | none => d.prov
      | some x =>
        let p := d.prov.filter (·.1 != x)
        match d.source claims hs s' op with
        | some h => (x, h) :: p
        | none => p
    let later (x : String) : Bool :=
      rest.any fun b => (uses b.op).any fun y => y == x || (prov.find? (·.1 == y)).map (·.2) == some (.name x)
    let lastUse := held.filter fun n => match n.holder with | .name x => !later x | _ => false
    let entries :=
      created ++ early ++ (gone.filter (!owning ·)).map (fun n => Entry.giveBack n.holder.label) ++ begun ++
        destroyed ++ (gone.filter owning).map (fun n => Entry.giveBack n.holder.label) ++
        lastUse.map fun n => Entry.giveBack n.holder.label
    (entries, some { state := s', held := held.filter (!lastUse.contains ·), idle := idle ++ lastUse.map (·.holder)
                     prov })

/-- One operation as booked: its entries, and the loans out after it. -/
structure Step where
  entries : List Entry
  loans : List Loan
  deriving Repr, Inhabited

/-- Post a run operation by operation, until it stops. -/
def postAll (m : Model) (claims : Program.Claims) (hs : Handles) : Desk → List Act → List Step
  | _, [] => []
  | d, a :: rest =>
    match d.post m claims hs a rest with
    | (es, none) => [{ entries := es, loans := gather d.held }]
    | (es, some d') => { entries := es, loans := gather d'.held } :: postAll m claims hs d' rest

/-- The books of a run, operation by operation: the trace inside the
run's outermost block, which is ended after it. -/
def steps (m : Model) (claims : Program.Claims) (hs : Handles) (t : List Act) : List Step :=
  postAll m claims hs { state := (runFrom m {} [.beginBlock]).state?.getD {} } (t ++ [{ op := .endBlock }])

/-- The entries the run realizes. -/
def derive (m : Model) (claims : Program.Claims) (hs : Handles) (t : List Act) : List Entry :=
  (steps m claims hs t).flatMap (·.entries)

/-- Why the derived books do not balance, if they do not. -/
def derivedImbalance (m : Model) (claims : Program.Claims) (hs : Handles) (t : List Act) : Option Imbalance :=
  match audit (derive m claims hs t) with
  | .error e => some e
  | .ok _ => none

/-- Do the derived books balance? -/
def derivedBalances (m : Model) (claims : Program.Claims) (hs : Handles) (t : List Act) : Bool :=
  (derivedImbalance m claims hs t).isNone

/-- The term of the loans of an object: for each operation of the run,
whether a loan of it is out after it. -/
def term (m : Model) (claims : Program.Claims) (hs : Handles) (t : List Act) (o : ObjId) : List Bool :=
  (steps m claims hs t).map fun st => st.loans.any (·.object == objLabel o)

/-! ## The hand-booked traces as the check -/

open Pointers Warrant

/-- The handles of a lend of `Proxy`: its pointer name `h`, which refers
to the lent alternative's type. -/
def lendHandles (l : Lend) : Handles := [("h", l.target.referred)]

/-- `const int`. -/
def cint : Ty := .const int

/-- The hand-booked traces of `Ledger`, each with the handles its trace
declares: `const int* h` where the comment says so, the lend's target
for a lend of `Proxy`, and none where the handle is the model's class. -/
def checked : List (Booked × Handles) :=
  [ (lendRead, [("h", cint)]), (lendCopyRead, [("h", cint), ("c", cint)]), (lendReadThenChange, [("h", cint)])
  , (loanToParameter, lendHandles Proxy.loanToParameter), (ownerBlockEnds, lendHandles Proxy.ownerBlockEnds)
  , (alternativeChanges, lendHandles Proxy.alternativeChanges)
  , (constRefParameter, lendHandles Proxy.constRefParameter)
  , (valueResultHandle, lendHandles Proxy.valueResultHandle), (rvalueOwner, lendHandles Proxy.rvalueOwner)
  , (mutableLoan, []), (copiedMutableLoan, []), (copiedImmunity, [("h", cint), ("c", cint)]) ]

/-- The books `derive` computes for a hand-booked trace. -/
def derivedOf (b : Booked) (hs : Handles) : Option Imbalance :=
  derivedImbalance Proxy.model Proxy.claims hs (acts b.trace)

/-- On each hand-booked trace, the derived books balance exactly when the
hand-written ones do. -/
theorem derived_books_agree : checked.all (fun (b, hs) => (derivedOf b hs).isNone == balances b) = true := by
  decide +kernel

/-- And for the same reason, but on one trace. The value result that is
itself a handle was booked by hand as a loan from the callee's variable,
destroyed with the callee's block. The derived books cannot see inside a
call: the call returns a pointer the machine has already made invalid,
so the handle names no loan, and its read is refused as a read by
nothing held. -/
theorem derived_reasons :
    checked.map (fun (b, hs) => derivedOf b hs == imbalance b) =
      [true, true, true, true, true, true, true, false, true, true, true, true] ∧
    derivedOf valueResultHandle (lendHandles Proxy.valueResultHandle) = some .notHeld ∧
    imbalance valueResultHandle = some .destroyedUnderLoan := by decide +kernel

/-- What `derive` posts for the copied read-only handle: the entries the
hand booking wrote, but that each name goes back after its last use. -/
theorem derived_copy_read :
    derive Proxy.model Proxy.claims [("h", cint), ("c", cint)] (acts lendCopyRead.trace) =
      [ .own "#0", .lend "#0" "h", .copy "h" "c", .read "h", .giveBack "h", .read "c", .giveBack "c"
      , .destroy "#0" ] := by decide +kernel

/-! ## The proxy's lends, booked by the machine -/

/-- The books `derive` computes for a lend of `Proxy`. -/
def bookedLend (l : Lend) : Option Imbalance :=
  derivedImbalance Proxy.model Proxy.claims (lendHandles l) (acts l.trace)

/-- The four lends both rules accept that reach the hazard do not
balance when the machine books them, and the two lends the refusal test
refuses that are free of it do, the loan to a parameter among them. The
outcome is the one booked by hand, and on the value result for the
reason of `derived_reasons`. -/
theorem derived_proxy_books :
    Proxy.acceptedHazards.map bookedLend =
      [some .destroyedUnderLoan, some .changeUnderLoan, some .destroyedUnderLoan, some .notHeld] ∧
    Proxy.refusedSafe.all (fun l => (bookedLend l).isNone) = true ∧ bookedLend Proxy.loanToParameter = none ∧
    bookedLend Proxy.rvalueOwner = some .destroyedUnderLoan := by decide +kernel

/-! ## The term -/

/-- A handle `a` holding `x`, and a handle `b` in a block of its own,
assigned from `a`: `int* x = new int(7); Handle a{x}; { Handle b{}; b = a; }`. -/
def copiedHandle : List Act :=
  acts (fresh "x" 7 ++ make handle "a" ++ [.beginBlock, .var "b" cHandle .value, .addr "b_" "b", .assign "b_" "a_",
    .endBlock])

/-- The same, both handles in one block, and each then overwritten with a
null pointer, `a` first. -/
def nulledHandles : List Act :=
  acts (fresh "x" 7 ++ make handle "a" ++
    [.var "b" cHandle .value, .addr "b_" "b", .assign "b_" "a_", .member "a_q" "a_" 0, .nullPtr "n" int,
     .storePtr "a_q" "n", .member "b_q" "b_" 0, .storePtr "b_q" "n"])

/-- The same as `copiedHandle`, with `b = std::move(a);`. -/
def movedHandle : List Act :=
  acts (fresh "x" 7 ++ make handle "a" ++ [.beginBlock, .var "b" cHandle .value, .addr "b_" "b"]) ++
    [moveFrom "b_" "a_"] ++ acts [.endBlock]

/-- A loan through two copies of the model's handle is out until both
are destroyed or overwritten. With `b` destroyed first it is out until
`a` is, at the end of the run; with both overwritten it is out until the
second. A move ends the moved-from name: the loan ends with `b`, while
`a` is alive and still holds the pointer, so that read off the state
alone the loan would still be out. The books balance for the move and
not for the copy, for the reason of `ledger_rejects_copied_mutable_loan`:
the handle is `int*`, its loan a right, and a move hands the right on
where a copy duplicates it. -/
theorem handle_term_ends_with_last_name :
    term Proxy.model Proxy.claims [] copiedHandle 0 = List.replicate 4 false ++ List.replicate 6 true ++ [false] ∧
    term Proxy.model Proxy.claims [] nulledHandles 0 =
      List.replicate 4 false ++ List.replicate 8 true ++ List.replicate 2 false ∧
    term Proxy.model Proxy.claims [] movedHandle 0 =
      List.replicate 4 false ++ List.replicate 5 true ++ List.replicate 2 false ∧
    ((run Proxy.model ((movedHandle.map (·.op)))).state?.map (Loan.of Proxy.claims [])) =
      some [{ holders := ["#1"], object := "#0", right := true }] ∧
    derivedImbalance Proxy.model Proxy.claims [] movedHandle = none ∧
    derivedImbalance Proxy.model Proxy.claims [] copiedHandle = some .rightDuplicated := by decide +kernel

/-- `int x = 1; { const int& r = x; }`. -/
def boundLvalue : List Act :=
  acts (Temporaries.x1 ++ [.beginBlock, .ref "r" (.lref Temporaries.cint) (.lvalue "px"), .endBlock])

/-- A binding's loan is out exactly while the binding is alive: from its
declaration to the end of its block, while `x` lives on to the end of
the run. The books balance. -/
theorem binding_term_is_reference_lifetime :
    term Temporaries.model [] [] boundLvalue 0 = [false, false, false, true, false, false] ∧
    derive Temporaries.model [] [] boundLvalue = [.own "#0", .lend "#0" "r", .giveBack "r", .destroy "#0"] := by
  decide +kernel

/-- `{ const int& r = 1; }`. -/
def boundTemporary : List Act :=
  acts [.beginBlock, .ref "r" (.lref Temporaries.cint) (.prvalue Temporaries.int (.scalar 1)), .endFullExpression,
    .endBlock]

/-- A reference that extends a temporary holds a loan of it whose term is
the reference's lifetime: it is lent where the temporary is made, it is
out past the end of the full-expression, and the end of the block gives
it back and then destroys the temporary. The owning theorem
`Extended.extended_reference_owns` is the second half of that step. -/
theorem extended_temporary_term :
    term Temporaries.model [] [] boundTemporary 0 = [false, true, true, false, false] ∧
    (steps Temporaries.model [] [] boundTemporary).map (·.entries) =
      [[], [.own "#0", .lend "#0" "r"], [], [.giveBack "r", .destroy "#0"], []] := by decide +kernel

/-- `int* x = new int(7); { Owner o{x}; }`. -/
def ownerBlock (c : Ty) : List Act := acts (fresh "x" 7 ++ [.beginBlock] ++ holding c "o" "x" ++ [.endBlock])

/-- The `unique_ptr` shape claimed as lending is booked as a loan, and its
books do not balance at its own destruction: its destructor deletes the
referent while its name is out. Unclaimed, the same run balances, and so
does the handle claimed. The claim is where the fault lies. -/
theorem false_claim_books_a_loan :
    derive Proxy.model [(warrant, [cOwner])] [] (ownerBlock cOwner) =
      [.own "#0", .own "#1", .change "#1", .lend "#0" "#1" true, .destroy "#1", .destroy "#0", .giveBack "#1"] ∧
    derivedImbalance Proxy.model [(warrant, [cOwner])] [] (ownerBlock cOwner) = some .destroyedUnderLoan ∧
    derivedImbalance Proxy.model [] [] (ownerBlock cOwner) = none ∧
    derivedImbalance Proxy.model [(warrant, [cHandle])] [] (ownerBlock cHandle) = none := by decide +kernel

/-- What the books cannot say. A reference read from the handle is booked
to the handle it was loaded from, so a read through it after the handle
is destroyed is a read by a name that holds nothing. The run is defined,
and the warrant's first fact is that it is: a reference read from a
lender outlives the lender. The books could count the reference as a
name of its own, a copy, but for a mutable loan that duplicates a right. -/
theorem loaded_read_outlives_its_name :
    derivedImbalance Proxy.model Proxy.claims [] (acts (keeps handle .destroyed)) = some .notHeld ∧
    (run Proxy.model (keeps handle .destroyed)).isDefined = true ∧ outlivesOn handle .destroyed = true := by
  decide +kernel

/-! ## The shared owner, booked -/

/-- The claim that `shared_ptr` lends. `docs/decisions.md#shared-owners`
does not make it up front; the runs are booked with it and without. -/
def sharedClaims : Program.Claims := [(warrant, [Shared.sharedPtr])]

/-- The copy of `copyOf` written into the trace, so that `derive` sees
the counter's update: `b.c = a.c; ++b.c->self->n;`, through the count's
own pointer to itself. -/
def retainedBySelf : List Act :=
  acts (Shared.start ++ [.var "b" Shared.sharedPtr .value, .addr "b_" "b", .member "b_c" "b_" 0,
    .member "a_c2" "a_" 0, .loadPtr "c" "a_c2", .storePtr "b_c" "c"] ++ Shared.retain "c")

/-- The same, with the update through the `shared_ptr`'s own pointer,
`++b.c->n`. The pointer is to `const`, so this is ill-formed C++; the
machine runs it, because its member access does not carry the `const`
of the pointer to the member. -/
def retainedThrough : List Act :=
  acts (Shared.start ++ [.var "b" Shared.sharedPtr .value, .addr "b_" "b", .member "b_c" "b_" 0, .member "a_c2" "a_" 0,
    .loadPtr "c" "a_c2", .storePtr "b_c" "c", .member "cn" "c" 0, .addTo "cn" 1])

/-- Booked by `derive` with the claim, a copy of a `shared_ptr` is a loan
from the count: the first `shared_ptr` (`#5`) is lent the count (`#1`)
read-only, and the copy (`#7`) is booked as another name of that loan.
The copy's destruction gives its name back and balances. The books do
not balance at the last copy: its destruction releases the count, the
count's destructor deletes the pointee, and its name goes back after,
since `owns` says that copy reaches the count. That is the `unique_ptr`
shape's result under the false claim (`false_claim_books_a_loan`), and a
lone `shared_ptr` gets it too.

When the last two copies end in one operation, here the run's outermost
block, the books balance. Which name goes back after the destruction is
asked of the state before the operation, and there neither copy is the
last, so both go back first. So the claimed books balance on a run that
destroys every copy only when the last two go together.

Without the claim nothing is lent, and every run balances: objects made,
changed by their owner and destroyed. -/
theorem shared_copy_is_a_loan :
    derive Shared.model sharedClaims [] (acts Shared.lastCopy) =
      [ .own "#0", .own "#1", .change "#1", .change "#1", .change "#1", .own "#5", .change "#5"
      , .lend "#1" "#5" false, .own "#7", .copy "#5" "#7", .giveBack "#7", .destroy "#7", .destroy "#5", .destroy "#1"
      , .destroy "#0", .giveBack "#5" ] ∧
    derivedImbalance Shared.model sharedClaims [] (acts Shared.lastCopy) = some .destroyedUnderLoan ∧
    derivedImbalance Shared.model sharedClaims [] (acts Shared.start) = some .destroyedUnderLoan ∧
    derivedImbalance Shared.model sharedClaims [] (acts Shared.twoCopies) = none ∧
    derive Shared.model [] [] (acts Shared.lastCopy) =
      [ .own "#0", .own "#1", .change "#1", .change "#1", .change "#1", .own "#5", .change "#5", .own "#7"
      , .destroy "#7", .destroy "#5", .destroy "#1", .destroy "#0" ] ∧
    [Shared.start, Shared.twoCopies, Shared.lastCopy].all
      (fun t => derivedBalances Shared.model [] [] (acts t)) = true := by decide +kernel

/-- The count is its own owner in the books. Its counter is changed
inside the bodies of the copy and the destructor, which `derive` does
not step into, so the claimed books of `shared_copy_is_a_loan` hold no
write to it. Written into the trace through the count's `self` pointer,
the update is booked to no name, as the owner's `change` of the count,
and refused as a change under loan: a read-only loan says the count
keeps its value, and the counter is part of it. Written through the
`shared_ptr`'s pointer to `const`, it is booked as a write by that name,
and refused as a write under an immunity. -/
theorem count_updates_are_the_owners :
    (derive Shared.model sharedClaims [] (acts Shared.lastCopy)).all
      (fun e => match e with | .write _ => false | _ => true) = true ∧
    derivedImbalance Shared.model sharedClaims [] retainedBySelf = some .changeUnderLoan ∧
    (derive Shared.model sharedClaims [] retainedBySelf).contains (.change "#1") = true ∧
    derivedImbalance Shared.model sharedClaims [] retainedThrough = some .writeUnderImmunity := by
  decide +kernel

end Overload.Lending.Ledger
