-- Overload/Lending/Resource.lean                                    -*-lean-*-
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-!
# A name for a resource, and a debt to it

A first cut, and a proposal (`docs/decisions.md#resource-books`). The
ledger of `Overload/Lending/Ledger.lean` books a loan of an object's
value. An object that uses a resource, a memory resource or an execution
context, holds something else, and usually two things:

* a *name* for the resource. It is copied freely, every copy is as good
  as another, and all it needs is that the resource is still there. In
  the ledger's words it is one more name on an immunity, and the fact it
  names is that the resource has not ended.
* a *debt* to the resource: a block to give back, work to complete. It
  has one holder and is settled once, with the resource it is owed to or
  with one of the same kind. In the ledger's words it is a right.

An allocator-aware string holds both and so hides the difference. A
scheduler and a sender hold a name and no debt. A started operation
holds both. What a move, a copy and an assignment do follows from which
is held.

These books stand alone. They import nothing, no run of the machine
stands beside them, and the entries are written by hand, as the first
ledger's were: nothing here ties an entry to an operation of a program.
A debt is booked without a direction. A resource lends a string its
block, and a run loop borrows an operation from its client until the
work completes; either is one debt, to be settled before the resource
ends and before its holder lets go of its name.

What is not here. A resource that forgives what it is owed when it ends,
as an arena does, or by `release()`. A resource the type gives outright,
the heap behind `std::allocator`: it is booked as a resource that never
ends, and its holders take a name like any other. The holder of a name
being itself an object with a lifetime.

What comes out:

* an allocator-aware value given out of the scope of its arena does not
  balance, for the debt; the same value copied out, with a debt to a
  resource that lasts, does;
* a sender that leaves the scope of its run loop does not balance, for
  the name, and the booking is the same whether it was moved or copied:
  a copy does not end this loan;
* between resources of different kinds an assignment that leaves each
  debt where it was balances, and one that hands the source's debt to
  the target does not;
* a holder may take another name once its own debts are settled, and not
  before, which is the assignment of a `shared_ptr`, and of a container
  whose allocator propagates.
-/

namespace Overload.Lending.Resource

/-- An entry in the books. Resources, holders and debts are named as the
entry's author names them. -/
inductive Entry where
  /-- A resource begins. Resources of one `kind` are equal: what is owed
  to one may be settled with another. -/
  | resource (r : String) (kind : String := r)
  /-- `h` takes a name for `r`, from the resource itself. -/
  | name (r h : String)
  /-- `h'` is made from `h`, by copy or by move: another name for the
  resource `h` names. -/
  | copyName (h h' : String)
  /-- `h` is assigned from `h'`: it lets go of its name and takes the one
  `h'` holds. -/
  | rebind (h h' : String)
  /-- `h` is done with its name. -/
  | drop (h : String)
  /-- The resource `h` names issues `h` the debt `d`. -/
  | issue (h d : String)
  /-- The debt `d` passes to `h'`. -/
  | hand (d h' : String)
  /-- `h` settles `d` with the resource it names. -/
  | discharge (h d : String)
  /-- The resource ends. -/
  | finish (r : String)
  deriving Repr, DecidableEq, Inhabited

/-- A debt out: what it is, the resource it is owed to, and who holds
it. -/
structure Debt where
  id : String
  owed : String
  holder : String
  deriving Repr, DecidableEq, Inhabited

/-- The books: each resource with its kind, each holder with the
resource it names, and the debts out. -/
structure Books where
  resources : List (String × String) := []
  names : List (String × String) := []
  debts : List Debt := []
  deriving Repr, DecidableEq, Inhabited

/-- Why the books do not balance. -/
inductive Imbalance where
  /-- An entry names a resource that has not begun or has ended. -/
  | noResource
  /-- A holder with no name does what needs one. -/
  | notNamed
  /-- A holder that has a name is given a second; an assignment is a
  `rebind`. -/
  | alreadyNamed
  /-- A debt nobody holds, or not held by the holder named. -/
  | notHeld
  /-- A debt has one holder: it is issued once. -/
  | debtDuplicated
  /-- A debt settled with a resource of another kind than the one it is
  owed to. -/
  | wrongResource
  /-- A holder let go of its name, or took another, holding a debt the
  change leaves it unable to settle. -/
  | strandedDebt
  /-- The resource ended while it was owed. -/
  | endedWhileOwed
  /-- The resource ended while it was named. -/
  | endedWhileNamed
  /-- The path ended with a name or a debt out. -/
  | outstanding
  deriving Repr, DecidableEq, Inhabited

namespace Books

def kindOf (b : Books) (r : String) : Option String := (b.resources.find? (·.1 == r)).map (·.2)

def nameOf (b : Books) (h : String) : Option String := (b.names.find? (·.1 == h)).map (·.2)

/-- The debts `h` holds. -/
def heldBy (b : Books) (h : String) : List Debt := b.debts.filter (·.holder == h)

/-- May what is owed to `r'` be settled with `r`? -/
def settles (b : Books) (r r' : String) : Bool :=
  match b.kindOf r, b.kindOf r' with
  | some k, some k' => k == k'
  | _, _ => false

/-- Post one entry. -/
def post (b : Books) : Entry → Except Imbalance Books
  | .resource r kind => .ok { b with resources := (r, kind) :: b.resources }
  | .name r h =>
    if (b.kindOf r).isNone then .error .noResource
    else if (b.nameOf h).isSome then .error .alreadyNamed
    else .ok { b with names := (h, r) :: b.names }
  | .copyName h h' =>
    match b.nameOf h with
    | none => .error .notNamed
    | some r =>
      if (b.nameOf h').isSome then .error .alreadyNamed else .ok { b with names := (h', r) :: b.names }
  | .rebind h h' =>
    match b.nameOf h' with
    | none => .error .notNamed
    | some r =>
      if (b.heldBy h).all (b.settles r ·.owed) then
        .ok { b with names := (h, r) :: b.names.filter (·.1 != h) }
      else .error .strandedDebt
  | .drop h =>
    if (b.nameOf h).isNone then .error .notNamed
    else if (b.heldBy h).isEmpty then .ok { b with names := b.names.filter (·.1 != h) }
    else .error .strandedDebt
  | .issue h d =>
    match b.nameOf h with
    | none => .error .notNamed
    | some r =>
      if b.debts.any (·.id == d) then .error .debtDuplicated
      else .ok { b with debts := { id := d, owed := r, holder := h } :: b.debts }
  | .hand d h' =>
    if b.debts.any (·.id == d) then
      .ok { b with debts := b.debts.map fun k => if k.id == d then { k with holder := h' } else k }
    else .error .notHeld
  | .discharge h d =>
    match b.debts.find? (fun k => k.id == d && k.holder == h) with
    | none => .error .notHeld
    | some k =>
      match b.nameOf h with
      | none => .error .notNamed
      | some r =>
        if b.settles r k.owed then .ok { b with debts := b.debts.filter (·.id != d) } else .error .wrongResource
  | .finish r =>
    if (b.kindOf r).isNone then .error .noResource
    else if b.debts.any (·.owed == r) then .error .endedWhileOwed
    else if b.names.any (·.2 == r) then .error .endedWhileNamed
    else .ok { b with resources := b.resources.filter (·.1 != r) }

end Books

/-- Post the entries in order and close the books: no name and no debt
may be out at the end. -/
def audit (es : List Entry) : Except Imbalance Unit :=
  match es.foldlM Books.post {} with
  | .error e => .error e
  | .ok b => if b.names.isEmpty && b.debts.isEmpty then .ok () else .error .outstanding

/-- Do the books balance? -/
def balances (es : List Entry) : Bool :=
  match audit es with
  | .ok _ => true
  | .error _ => false

/-- Why not, if not. -/
def imbalance (es : List Entry) : Option Imbalance :=
  match audit es with
  | .error e => some e
  | .ok _ => none

/-- A Give: `h'` is move-constructed from `h`, and takes its name and the
debts listed. `h` keeps its name until it is dropped, as a moved-from
string keeps its allocator. -/
def give (h h' : String) (debts : List String) : List Entry := .copyName h h' :: debts.map (.hand · h')

/-! ## A value and its arena -/

/-- `pmr::string f() { monotonic_buffer_resource arena;
pmr::string s(text, &arena); return s; }`, and the caller destroys the
result. The result holds the block and names the arena. -/
def arenaGiven : List Entry :=
  [.resource "arena", .name "arena" "s", .issue "s" "block"] ++ give "s" "out" ["block"] ++
  [.drop "s", .finish "arena", .discharge "out" "block", .drop "out"]

/-- The same with `return pmr::string(s, &heap);` for a resource that
outlasts the call: an Own. The copy has a debt of its own, to the
resource it was told to use. -/
def arenaCopied : List Entry :=
  [.resource "heap", .resource "arena", .name "arena" "s", .issue "s" "block", .name "heap" "out", .issue "out" "copy",
   .discharge "s" "block", .drop "s", .finish "arena", .discharge "out" "copy", .drop "out"]

/-- A Give out of the scope of the arena does not balance: the arena
ends while it is owed. The Own does. -/
theorem give_out_of_arena_is_owed :
    imbalance arenaGiven = some .endedWhileOwed ∧ balances arenaCopied = true := by decide +kernel

/-! ## A sender and its run loop -/

/-- `auto f() { run_loop loop; auto sender = schedule(loop.get_scheduler());
return sender; }`. This is the booking whether the sender is moved out
or copied out: either makes one more name. -/
def senderLeaves : List Entry :=
  [.resource "loop", .name "loop" "sch", .copyName "sch" "sender"] ++ give "sender" "out" [] ++
  [.drop "sender", .drop "sch", .finish "loop", .drop "out"]

/-- Within the scope of the loop: the sender is connected, the operation
started, the loop runs it, and everything ends before the loop does. -/
def senderRuns : List Entry :=
  [.resource "loop", .name "loop" "sch", .copyName "sch" "sender", .copyName "sender" "op", .issue "op" "work",
   .discharge "op" "work", .drop "op", .drop "sender", .drop "sch", .finish "loop"]

/-- The loop is destroyed with the work queued. `~run_loop` calls
`terminate` here. -/
def loopEndsOwed : List Entry :=
  [.resource "loop", .name "loop" "sch", .copyName "sch" "op", .issue "op" "work", .finish "loop"]

/-- The operation is destroyed with its work queued. -/
def operationEndsOwing : List Entry :=
  [.resource "loop", .name "loop" "sch", .copyName "sch" "op", .issue "op" "work", .drop "op"]

/-- A sender out of the scope of its loop does not balance, and it holds
no debt: the loop ends while it is named. A copy made no difference to
the booking, so unlike the string's there is no Own that ends this
loan. Used within the loop's scope it balances. -/
theorem sender_out_of_scope_is_named :
    imbalance senderLeaves = some .endedWhileNamed ∧ balances senderRuns = true := by decide +kernel

/-- A debt is settled before either side ends. -/
theorem work_is_settled_first :
    imbalance loopEndsOwed = some .endedWhileOwed ∧ imbalance operationEndsOwing = some .strandedDebt := by
  decide +kernel

/-! ## Assignment -/

/-- The start of `t = std::move(s)`: `s` holds `a` from the resource `A`
and `t` holds `b` from `B`. `B` is of the kind given. -/
def twoStrings (kindOfB : String) : List Entry :=
  [.resource "A" "a-kind", .resource "B" kindOfB, .name "A" "s", .issue "s" "a", .name "B" "t", .issue "t" "b"]

/-- The end: both are destroyed, and then the resources. -/
def twoStringsEnd (debtsOfS debtsOfT : List String) : List Entry :=
  debtsOfS.map (.discharge "s" ·) ++ [.drop "s"] ++ debtsOfT.map (.discharge "t" ·) ++
  [.drop "t", .finish "A", .finish "B"]

/-- `t = std::move(s)` for `pmr::string`s on resources that are not
equal: no debt moves. The value is copied into `t`'s own block. -/
def assignKeeps : List Entry := twoStrings "b-kind" ++ twoStringsEnd ["a"] ["b"]

/-- The same assignment done as a move between equal allocators does it:
`t` returns its block and takes `s`'s, and keeps its own name. -/
def assignTakes (kindOfB : String) : List Entry :=
  twoStrings kindOfB ++ [.discharge "t" "b", .hand "a" "t"] ++ twoStringsEnd [] ["a"]

/-- An allocator that propagates on move assignment, and equally the
move assignment of a `shared_ptr` made by `allocate_shared` or of a
`unique_ptr` with a stateful deleter: the target settles what it owes,
then takes the source's name with the source's debt. -/
def assignRebinds : List Entry :=
  twoStrings "b-kind" ++ [.discharge "t" "b", .rebind "t" "s", .hand "a" "t"] ++ twoStringsEnd [] ["a"]

/-- The name is taken first, with the target's own debt still out. -/
def rebindsOwing : List Entry := twoStrings "b-kind" ++ [.rebind "t" "s"]

/-- Between resources that are not equal, leaving each debt where it is
balances and handing the source's debt to the target does not: the
target would settle it with the wrong resource. Between equal resources
the hand-over balances. Which case a run is in is a fact of the two
resources and of no type. -/
theorem unequal_give_is_an_own :
    balances assignKeeps = true ∧ imbalance (assignTakes "b-kind") = some .wrongResource ∧
    balances (assignTakes "a-kind") = true := by decide +kernel

/-- A holder may take another name once its debts are settled, and not
while one is out. -/
theorem name_changes_after_debts :
    balances assignRebinds = true ∧ imbalance rebindsOwing = some .strandedDebt := by decide +kernel

/-- `a = b;` for two schedulers, after a sender was made from `a`. The
sender still names the first loop. -/
def schedulerRebinds : List Entry :=
  [.resource "loopA", .resource "loopB", .name "loopA" "a", .name "loopB" "b", .copyName "a" "made", .rebind "a" "b",
   .drop "made", .drop "a", .drop "b", .finish "loopA", .finish "loopB"]

/-- A name with no debt is assigned freely. -/
theorem scheduler_rebinds : balances schedulerRebinds = true := by decide +kernel

/-- In general: a holder with no debts may take any name another holder
has. That an allocator alone is not assignable is not a fact of these
books. -/
theorem rebind_without_debts (b : Books) (h h' r : String) (named : b.nameOf h' = some r)
    (free : b.heldBy h = []) : ∃ b', b.post (.rebind h h') = .ok b' := by
  simp [Books.post, named, free]

/-- A resource that ends leaves no debt owed to it and no name for it. -/
theorem finish_leaves_nothing (b b' : Books) (r : String) (ended : b.post (.finish r) = .ok b') :
    b.debts.any (·.owed == r) = false ∧ b.names.any (·.2 == r) = false := by
  simp only [Books.post] at ended
  split at ended
  · cases ended
  · split at ended
    · cases ended
    · split at ended
      · cases ended
      · rename_i owed named
        exact ⟨Bool.eq_false_iff.mpr owed, Bool.eq_false_iff.mpr named⟩

end Overload.Lending.Resource
