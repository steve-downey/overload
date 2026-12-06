# Handoff

The state of the work at the last session's end, for the next session to read after `plan.md`.
Rewritten when a phase closes; the dated line says which.

## Where things stand, 6 December 2026

Phase 18, the term of a loan, has all nine stages landed, on its feature branch `term-of-a-loan`.
Phases 16 and 17 are on `main`.

`term-of-a-loan` was cut from `main` on 6 December 2026, at the author's direction.
Each stage is a pull request into it, stacked on the one before while that one is open: `loan-term-plan`, then `relation-forms-lending`, `scalar-trait`, `extension-paths`, `loan-term`, `shared-owners`, `warrant-induction`, `lending-differential` and `loan-term-docs`.
As the lower ones land, the ones above retarget to `term-of-a-loan`.
When the stack has landed, `term-of-a-loan` merges to `main` with a merge commit whose message describes the phase, and is deleted.
Nothing of the phase is on `main` yet, so links to phase 18 on `main`, the model document's among them, resolve once that merge is made.
`lake build`, `lake test`, `make citations`, `make drift-check` and `make lint` pass at the top of the stack.

On the Standard side the phase added the relation forms of phase 17's pointer, binding and temporary operations (`Overload/Object/ReferenceRelations.lean`), the standard conversions between scalar types and the trait over them (`Overload/Traits.lean`), the extension paths and contexts with the backing array of an `initializer_list` (`Overload/Object/Temporaries.lean`), `Op.addTo` and `Op.ifZero`, and the differential cases for references, temporaries and the trait (`Overload/Object/ReferenceEmit.lean`).
On the lending side: `LoanTerm.lean`, the books computed from a run, kept apart with the ledger; `Shared.lean`, a shared owner as a handle onto a count; and `EveryRun.lean`, the warrant's first fact for the model's handle by induction over a grammar of runs.
`docs/guide.md` has a section for each, `docs/findings.md` a section for the phase, and the plan's phase 18 section the answers for the model document.

### What phase 18 leaves owed

- Relation forms for the six new clauses of `step`: `forRange`, `structuredBinding`, `initList` and `returnList` from [extension-paths](plan.md#extension-paths), `addTo` and `ifZero` from [shared-owners](plan.md#shared-owners-stage) ([spec-style](decisions.md#spec-style)).
  Still executable only from phase 17: `assignThrough`, `refMemberThrough`, `bindMembers`, `destructWithin`, the reference clauses of `call` and `construct`, and the block exit that ends a full-expression, with the other block operations.
- An empty `shared_ptr`, whose destructor needs a second conditional, on a null pointer.
  `weak_ptr`, aliasing constructors, custom deleters and the atomicity of the count stay out ([shared-owners](decisions.md#shared-owners)).
- The derived books give back the name of a holder whose destruction reaches its referent after that destruction, and ask `owns` in the state before the operation, so they do not see a shared owner's reach change within one operation ([loan-term](decisions.md#loan-term)).
  `derive` does not step into a call or a body, which is why the value result that is itself a handle is refused for another reason than by hand, and why the count's updates post no entry.
- The grammar's exclusions from `handle_outlives_every_run` ([warrant-induction](decisions.md#warrant-induction)): the operations that end a lifetime or reuse storage but a block's end, `new`, `delete`, `free` and `memcpy` among them; a write through any pointer; a handle onto an object other than the referent, and so an assignment from one; calls of any function but `get`; and references.
  For any type but the model's handle the first fact stays the semantic requirement `Lending.warrant`.
- The extension paths and contexts out of the fragment ([lifetime-extension-reach](decisions.md#lifetime-extension-reach)): subscripting, `.*`, the conditional and the comma, which need expressions; arrays of class type; the first, second, fifth, sixth and eighth contexts of [class.temporary]/5 to /9; a temporary aggregate with more than one reference member.
  A prvalue of a class whose constructor has a body is still owed from phase 17.
- Tuple-like structured bindings, whose `get` calls need calls returning class objects.
- The trait between two different pointer types, which needs a pointer or qualification conversion, and between the two spellings `unsigned` and `unsigned int` ([trait-residue](decisions.md#trait-residue)).
- A read checked against a member function's signature, which waits for ref-qualified members, still with [lend-selection](plan.md#lend-selection).
- A place reused, the model document's uninitialized object problem, still deferred at the author's direction of 4 December 2026.

### What waits on the author

- The ledger's correspondence as a whole, which is still read from slides and awaits Lisa Lippincott ([loan-ledger](decisions.md#loan-ledger)).
  Phase 18 adds a question for it: the ledger books a reference read from a lender to the name it came from, and the warrant takes it for another name of the loan (`loaded_read_outlives_its_name`).
- Whether a second destruction of a scalar at block exit, `{ int x = 1; std::destroy_at(&x); }`, is meant to be undefined: GCC 14 to 16 and Clang 19 to 24 reject it in constant evaluation, and no sentence the model cites makes it so ([findings](findings.md#compiler-disagreements)).

## Phase 16, as it stands

Phase 16, the object model, is on `main` with stages 1 to 7, merged beneath phase 17.
What it built is in its status entries in `plan.md`.

### What is owed

- The relation forms of the machine's remaining clauses: casts, `launder`, `start_lifetime_as`, `memcpy`, the block operations, `activate` and `construct` ([spec-style](decisions.md#spec-style)).
- Delegating constructors, constructors with parameters, exceptions in constructors, and members of class type with constructor bodies of their own ([construction-period](decisions.md#construction-period)).
- The author's reading of [initialization-profile](decisions.md#initialization-profile): the four readings the checker fixes where P4222R3 leaves room, aliasing above all.
- The findings' open question about `std::start_lifetime`.

The owed items of phase 15 stand as `plan.md` records them.

## What comes next

The phase 18 stack lands and `term-of-a-loan` merges to `main`.
The open areas list of `plan.md` is unchanged: Applicative and Monad need parameter packs and the expression fragment; the object model is now the place a typed expression fragment would get its lvalues from.

## How the work runs

A phase is planned from the pinned draft (`n5054`, clone at `~/src/cplusplus/draft`) into `plan.md` with a cross-reference table, design, stages and decisions.
"Begin" runs every stage, each a pull request on its own branch, stacked into the phase's feature branch, after the full check set; docs close the phase; push only when asked.
Conventions are in `CLAUDE.md`.
