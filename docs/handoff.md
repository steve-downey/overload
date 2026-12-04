# Handoff

The state of the work at the last session's end, for the next session to
read after `plan.md`. Rewritten when a phase closes; the dated line says
which.

## Where things stand, 4 December 2026

Phase 17, owning and lending, has all nine stages landed. Phase 16, the
object model, is still open beneath it; its state is the next section.

The work is a stack of branches, each a pull request against the one
before, at the author's direction: `lending-plan`, on the object model's
pull request, then `destruction-period`, `pointer-members`,
`references`, `temporaries`, `lending-warrant`, `lending-proxy`,
`loan-ledger` and `lending-docs`. `ccr-2a666569-5tbcud` is kept at the
top of the stack by merge, since the model document in
steve-downey/expected links into it. Nothing is merged to `main`.
`lake build`, `lake test`, `make citations` and `make drift-check` pass
at the top.

On the Standard side the phase added destructor bodies and the period
of destruction (`Overload/Object/Destruction.lean`), pointer values
held by objects (`Pointers.lean`), references as bindings of the state
with their fourteen special cases (`Reference.lean`,
`References.lean`), temporaries with the eight binding sites
(`Temporaries.lean`), and the trait
`Program.referenceConstructsFromTemporary`. On the lending side,
`Overload/Lending/`: `Owning.lean` for the destructor's reach,
`Warrant.lean` for the three facts and the `Semantic`, `Proxy.lean` for
the refusal test and the declaration against a dangling read, and
`Ledger.lean`, which nothing else imports. `docs/guide.md` has a
section for each, and `docs/findings.md` a section for the phase.

### What phase 17 leaves owed

- The relation forms of the new operations: pointers held by objects,
  reference bindings, temporaries (`decisions.md#spec-style`).
- Differential cases for references, temporaries and the trait. Clang
  18 has no `__reference_constructs_from_temporary`
  ([lending-proxy](decisions.md#lending-proxy)).
- Recursive lifetime extension through a reference member of a
  temporary aggregate, a prvalue of a class whose constructor has a
  body, arrays, `initializer_list`, and the contexts of
  [class.temporary]/7 to /10.
- The first fact of the warrant as a statement over every run of the
  model's handle, which needs an induction and not a `decide`.
- A read checked against a member function's signature, which waits
  for ref-qualifiers.
- The trait between two different scalar types.
- Shared owners.

### What waits on the author

- The reading of a copied immunity in the ledger
  ([loan-ledger](decisions.md#loan-ledger)): issued by the handle
  copied, or a second immunity from the owner. One theorem turns on it.
- The ledger's correspondence as a whole, which is read from slides.

## Phase 16, as it stood on 11 November 2026

Phase 16, the object model, is open with stages 1 to 7 landed on
the branch `claude/cpp-object-model-lean-gec6xk`. Fifteen phases are closed
before it. `Overload/Object/*.lean` is the object model: storage,
bytes, objects and their lifetime, pointers, the abstract machine of
nineteen operations, the access judgement in both forms with
`access_iff`, the `std::launder` and `std::start_lifetime_as` theorems,
the definition rule of the initialization profile with `not_sound` and
`not_complete`, and P4222R3's full rule set as a checker
(`Overload/Object/P4222.lean`) with the paper's examples reproduced and
the table of traces on which it and the object model disagree, and the
proposed wording P4416R0 as a rule set of the same checker
(`Overload/Object/P4416.lean`), its examples reproduced and its changes
to the table proved, and functions with bodies as traces, so that the
call-site attributes are checked and the callee run
(`Overload/Object/Functions.lean`), and constructor bodies with the
period of construction (`Overload/Object/Construction.lean`).
`OverloadTest/Object.lean` holds the guards. Every theorem is a
`decide`. `Overload/Object/Emit.lean` has twenty-two differential cases
with constant evaluation as the oracle, run on GCC 13 and Clang 18 (in the
earlier cloud session; on the author's machine Clang 18 selects
libstdc++ 16, which it cannot parse, so only GCC 15 and Clang 24 run
there) and on GCC 15 and Clang 24; the disagreements are filed in `findings.md`
and `differential/known-disagreements.txt`. Three const complete cases
are kept but not emitted, since libstdc++ 15 rejects `construct_at` on
a const pointer.

### What is owed

Recorded in `plan.md`, phase 16, stages 2 to 4, and the status entry:

- The relation forms of the machine's remaining clauses: casts,
  `launder`, `start_lifetime_as`, `memcpy`, the block operations,
  `activate` and `construct` (`decisions.md#spec-style`).
- The period of destruction, delegating constructors, constructors with
  parameters, exceptions in constructors, and members of class type
  with constructor bodies of their own (`decisions.md#construction-period`).
- The author's reading of `decisions.md#initialization-profile`: the
  four readings the checker fixes where P4222R3 leaves room, aliasing
  above all.
- Constructor bodies (P4222R3 §5.1, P4416R0 [profiles.init.class]/1),
  which need the period of construction: stage 4.

The owed items of phase 15 stand as `plan.md` records them.

### What comes next

The author's reading of the profile entry and
the findings' open question about `std::start_lifetime`. The open areas
list of `plan.md` is unchanged: Applicative and Monad need parameter
packs and the expression fragment; the object model is now the place a
typed expression fragment would get its lvalues from.

## How the work runs

A phase is planned from the pinned draft (`n5054`, clone at
`~/src/cplusplus/draft`) into `plan.md` with a cross-reference table,
design, stages and decisions; "Begin" runs every stage, each on its
own branch merged `--no-ff` after the full check set; docs close the
phase; push only when asked. Conventions are in `CLAUDE.md`.
