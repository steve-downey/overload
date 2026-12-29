# Decision log

Each section answers one question, identified by a slug named for the question, never for the chosen answer, so the slug survives a reversal.
The `assumed` attribute in the Lean sources names these slugs, and the citation index (`citations.md`) links each assumption back here.

Entry shape: Question / Status / Decision / Why / Log.

---

## draft-pin

**Question:** Which text does the model cite?
**Status:** DECIDED 13 October 2026; tag chosen 15 October 2026.
**Decision:** The final C++26 text.
Pinned to tag `n5054` of the cplusplus/draft repository, commit `45b03900ecb77e8964ba0c8e5ae1063387c2b7de` (working draft N5054, 16 July 2026).
A drift check compares each cited sentence with the current working draft and flags any citation that now points at different text.
**Why:** Stable names survive renumbering between drafts; a pin makes a citation a fact and not a moving target.
N5054 is the first working draft after the C++26 text was settled and is the tag the probe checks were read against.
**Log:**

- 2026-10-13 — Decided on the final C++26 text.
- 2026-10-15 — Pinned to `n5054`.
  Whether N5054 is byte-for-byte the C++26 DIS, or the first post-DIS working draft with editorial changes, is to be confirmed against the editors' report N5055; the drift check will show which cited paragraphs differ if the pin moves to the DIS tag.
- 2026-10-20 — `make drift-check-current` against the draft's main at `47974a2`: one cited paragraph differs, [temp.spec.partial.general]/7, cited by `reachable`.
  The change is markup in the example's comment, "using-declaration" set as a grammar term; the sentence the model transcribes is unchanged.
  No citation moves.

- 2026-10-21 — `make drift-check-current` on main at `47974a2`: [basic.fundamental]/1 differs from the pin only by a note, "plain `int`s are intended to have the natural width suggested by the architecture", removed on main; the normative sentences `representable` cites are unchanged.
  [temp.spec.partial.general]/7 as before.- 2026-10-24 — Phase 12 closed.
  `make drift-check-current` now reports five cited paragraphs that differ on main, the three new ones editorial: [class.dtor]/7, [special]/7 and [dcl.init.ref]/5 (`findings.md`).

---

## spec-style

**Question:** Is each mechanism a relation, a function, or both?
**Status:** DECIDED 13 October 2026, provisionally.
**Decision:** Both, with an agreement theorem.
Decided on the plan's reasoning, not on experience with the cost, so phase 1 reports what the agreement proof for deduction cost, and the question reopens if that is out of proportion.
**Why:** The relation transcribes the Standard one sentence per constructor; the function is what runs under `#eval` and drives the emitter.
The agreement theorem is what makes the executable side evidence about the transcription.
**Log:**

- 2026-10-13 — Decided.
- 2026-10-15 — Phase 1 cost report.
  `DeduceTy` has 11 constructors and `deduceTy` 12 equations.
  The agreement theorem (`deduceTy_sound`, `deduceTy_complete`) is 70 lines of tactic proof, the extension lemma another 55, each a routine structural induction with one `cases` per form.
  The cost is in proportion.
  What made it routine was keeping `Ty` one inductive type (argument lists are `nil`/`cons` constructors of `Ty`) instead of a nested or mutual definition; see the module docstring of `Overload/Syntax.lean`.
- 2026-10-16 — Deviation, to repair: partial ordering (`Overload/Ordering.lean`) and overload resolution (`Overload/Resolution.lean`) are given in the executable form only.
  Their relation forms, and the agreement theorems, are owed; matching has both (`PatternMatches`, `patternMatches_iff`).
  The executable forms carry the citations meanwhile, one per sentence, so the index is complete.
- 2026-10-16 — Partial specialization selection now has both forms: `Selects`, one constructor per case of [temp.spec.partial.match]/1, and `select_iff`.
  The relation is stated over the executable more-specialized, since ordering still has no relation form.
  The agreement proof is about 160 lines, most of it list bookkeeping for positions.
  Coherence and stability are proved from the relation, not from the function, which is the payoff the decision expected.
- 2026-10-17 — The deviation is repaired.
  `Overload/Specs.lean` gives partial ordering and overload resolution their relation forms, each constructor cited, with agreement theorems: `DeducePairs`, `AtLeastAsSpecialized`, `MoreSpecialized`, `BetterFunction`, `BestViable` and `Resolves`.
  The relations are built on `DeduceTy` and on each other.
  At the leaves they use the executable parts that are definitions rather than rules: the transformed template, the nominated types, the /9 denial, the gate, more-constrained and the ranking.
  The file is about 350 lines, most of it the agreement proofs.
  `Selects` is still stated over the executable more-specialized, which `moreSpecialized_iff` now makes interchangeable with the relation.
- 2026-11-11 — Deviation, to repair: the object model's machine (`Overload/Object/Machine.lean`) is given in the executable form, one cited clause per rule, with the relation form for the access judgement alone (`Access`, `access_iff`).
  The operations that create, destroy and assign owe their relation forms; phase 16, stage 3.
- 2026-11-12 — Deviation partly repaired, phase 16 stage 3.
  `Overload/Object/Relations.lean` gives indirection (`Deref`), destruction (`Destroy`), assignment (`Write` over `WriteTail`), storage reuse (`Reuse`) and creation (`CreateAfter`, `CreateObject`) their relation forms, one cited constructor per case, each with an agreement theorem; the executable side was factored to name the pieces (`destroyThrough`, `writeTail`, `reuseConstComplete`, `reuseParent`, `reuseKeeps`, `reuseState`, `createAfter`, `byteBufferState`) with no change of behaviour, which the existing `decide` proofs and the differential run checked.
  The leaves are executable definitions that are not rules: `pointAt` (`decisions.md#implicit-creation`), `unionActivation`, `reuseState`, `applyInit`.
  Still executable only: the clauses of `step` for casts, `launder`, `start_lifetime_as`, `memcpy` and the block operations, `activate`, and `construct`.
  The agreement proofs cost about 330 lines in all, most of it case analysis on the monadic bind, and came without a surprise: no relation found a case the function lacked.
- 2026-12-04 — `Machine.destructWithin` is executable only.
  Its relation form and agreement theorem are owed, with the other clauses of `step` listed above.
- 2026-12-04 — `loadThrough`, `storeThrough` and `assignThrough` are executable only; their relation forms are owed.
- 2026-12-04 — `glvalue`, `bindRef` and `refMemberThrough` are executable only.
  `Reference.memberAccess`, `idExpression` and `bindsDirectly` are functions with no relation beside them: each is a case split on a category and a type, and a relation would restate it.
- 2026-12-04 — `materialize`, `bindMembers` and the reference clauses of `call` and `construct` are executable only.
  `Site.fate` is a function with no relation beside it.
- 2026-12-04 — The lending side has no relations.
  `outlivesOn` and `copyAgreesOn` are runs, `Read` is data, and the warrant is a `Semantic` with no decision procedure, as every semantic requirement is.
- 2026-12-06 — Phase 18, stage relation-forms-lending: phase 17's operations have their relation forms, in `Overload/Object/ReferenceRelations.lean`.
  `LoadPointer` and `StorePointer` transcribe `loadThrough` and `storeThrough`, `Materialize` transcribes `materialize`, `Glvalue` transcribes `glvalue`, and `BindGlvalue` and `BindRef` transcribe `bindRef`, each with an `_agrees` theorem.
  The clauses of `step` for `loadPtr`, `storePtr`, `ref`, `temporary` and `endFullExpression` are `LoadPtrStep`, `StorePtrStep`, `RefStep`, `TemporaryStep` and `EndFullExpressionStep`, and `pointer_ops_agree`, `binding_ops_agree` and `temporary_ops_agree` are their agreement with `step`.
  The executable side was factored to name the pieces, with no change of behaviour: `convertedValue`, `convertedGlvalue` and `subobjectGlvalue` out of `glvalue`, and `bindGlvalue` out of `bindRef`.
  A step that can be erroneous is followed by a relation through `Behavior.Then`, the relational form of `>>=`, proved to agree with it once for every relation.
  The leaves are `ptr`, `refMemberThrough`, `readThrough`, `Site.fate` and `endBlockPlain`, so the block exit that ends a full-expression is still executable only, with the other block operations.
  Still executable only from phase 17: `assignThrough`, `refMemberThrough`, `bindMembers`, `destructWithin` and the reference clauses of `call` and `construct`.
- 2026-12-06 — Phase 18, stage [scalar-trait](plan.md#scalar-trait): `standardConversion` is a function with no relation beside it.
  Its outcome, `ScalarConversion`, is a specification type with one cited constructor per kind of conversion, and the function is a case split on two type names that a relation would restate, as `bindsDirectly` is.
- 2026-12-06 — Phase 18, stage [extension-paths](plan.md#extension-paths): `Glvalue` gained `base`, `cast` and three `aggregate` constructors, over the new relations `BaseGlvalue`, `CastGlvalue`, `TemporaryAggregate` and `HoldMember`, each with its `_agrees` theorem, and `BindGlvalue` gained `withHolder`.
  `BindGlvalue` now comes before `Glvalue` in `ReferenceRelations.lean`, since a temporary aggregate binds its member; `extendTemporary` is a new leaf.
  The four new clauses of `step`, `forRange`, `structuredBinding`, `initList` and `returnList`, are executable only, as the reference clauses of `call` and `construct` are.
- 2026-12-06 — Phase 18, stage [shared-owners](plan.md#shared-owners-stage): `Op.addTo` and `Op.ifZero` are executable only.
  `addTo` is `readThrough` then `writeThrough`, which the relations of `Access` and `Relations` already cover, and `ifZero` is a case on a value.

---

## library-dependency

**Question:** Does the development depend on Mathlib?
**Status:** DECIDED 13 October 2026.
**Decision:** Lean core plus Batteries, without Mathlib.
**Why:** The order theory needed is small enough to state by hand, and the development stays readable to a C++ audience and to its author.
**Log:**

- 2026-10-13 — Decided.
- 2026-10-15 — Batteries pinned at `v4.35.0` with Lean `v4.35.0` (see [toolchain-pin](#toolchain-pin)).
  Nothing from Batteries is used yet; the dependency is in place for the order theory of phases 3 and 4.

---

## expression-depth

**Question:** How much of the expression language is modelled?
**Status:** DECIDED 13 October 2026.
**Decision:** None for now, with validity as a pure oracle.
That suits the check of whether an object has the shape of a typeclass at all.
Reopen if a proof needs to see inside a call that a constraint depends on.
**Log:**

- 2026-10-13 — Decided.
- 2026-10-16 — The oracle is `Overload.Env`, tagged with this entry: what a variable template specialization instantiates to, whether an atomic constraint holds, and whether an argument converts to a non-dependent parameter type.
  `Env.ofProgram` derives one from a program's lookup declarations for the emitted cases; the draft's examples are reproduced with hand-written oracles in `OverloadTest/Steps.lean`.
- 2026-10-21 — Phase 10 adds one oracle, `Env.subobject`: the base subobject of a class value, for a derived value supplied to a base-typed constant parameter.
  `Env.ofProgram` computes it from the program's class declarations, as it computes `bases`.
- 2026-10-23 — Phase 11 planned a second oracle for the value a converting constructor gives a class-typed constant parameter, since a constructor body is an expression.
  It turned out not to need one: the oracle is `Env.initializer`, the former `subobject` renamed for what it now answers, the candidate initializer of [temp.arg.nontype]/3, and `Env.ofProgram` computes it as `Program.candidateInitializer`, whose user-defined case is the class's one value in the fragment (`findings.md`).
  Conversion functions and constructors are declarations by type (`user-defined-conversions`), still no expressions.
- 2026-10-24 — Phase 12 shrinks the oracle.
  The type traits and requires-expressions the fragment can state become judgements: `Constraint.trait` is answered by `Program.trait` from the types, the special member functions and the calls the model decides, and a requirement's expression is a call decided by `callAt`.
  The string atom and the oracle stay for the residue (`trait-residue`).
  Still no expressions: a default member initializer is a flag, a requirement is a call by callee and argument types.
- 2026-10-24 — Stage 5 of phase 12 landed.
  A requires-expression is an atom the environment answers; the base environment, `Env.ofProgram`, cannot resolve its calls, which need the lookup above it, so `Env.full` answers them one level deep (`Overload/Requires.lean`).
  The oracle's atoms are now expressions, traits, requires-expressions and unexpanded concept-ids.

---
- 2026-10-25 — Phase 15 planned: the operation object's constraint, the member call `TC.fmap(declval<F>(), declval<T>())`, is to leave the oracle (`memberAtomics` on the typeclass side) and be resolved on the instance's value type by `Env.fullWithin`, as a requires-expression and a class-callee trait are.
- 2026-10-26 — Landed as `fmapResolved` and `operation_constraint_is_member_call`: the member call is resolved on the type the instance declares its value to have.
  The oracle stays for the abstract object, as its specification; `inaccurate_oracle_example` is an argument list where the two differ.

## lookup-scope

**Question:** Is name lookup, including argument-dependent lookup, in the model?
**Status:** DECIDED 13 October 2026; reversed 20 October 2026.
**Decision:** Yes, for a fragment: namespace scopes and class scopes, unqualified lookup, argument-dependent lookup, member lookup, and the lookup of a dependent call in its two contexts, as P1787R6 wrote them and as they stand in N5054.
Out of the fragment, and stated as such: using-directives and using-declarations, inline and unnamed namespaces, block scopes, modules and reachability by import, friends, splices, parenthesized callees, conversion-function-ids, explicit object parameters.
A call's candidate set is computed from a program point and a scope; the existing resolution theorems keep their candidate-list parameter and the new theorems compose lookup with them.
**Why:** The claims the obligations rest on are lookup claims: a variable cannot be overloaded, argument-dependent lookup adds nothing when ordinary lookup finds an object, member lookup stops at the first class that declares the name, the lookup variable is one entity in every unit.
They were prose.
P1787R6 gives each a single-search formulation that fits the relation-plus-function style, so they can be theorems.
The plan's phase 9 section has the cross-reference and the stages.
**Decided by:** the author, on the plan of 20 October 2026.
**Log:**

- 2026-10-13 — Decided: no.
  Whatever is found outside the model is not part of the model.
  A customization point object such as `fmap` that dispatches to an instance is in the model, as a fixed candidate set.
  A member such as a hypothetical `std::vector::fmap`, or a delegation to `ranges::transform`, is outside it and enters only as an opaque candidate.
- 2026-10-15 — `Program.candidates` is the candidate set: the declarations with the callee's name, in order.
- 2026-10-20 — Reversed, as above.
  `Program.candidates` stays as the input of every existing theorem; a redeclaration in it is today two candidates and a spurious ambiguity, which phase 9's first stage repairs.
  The syntax is [scope-syntax](#scope-syntax).
- 2026-10-20 — Landed through member lookup: `Overload/Scope.lean`, `Names.lean`, `Adl.lean`, `Members.lean`.
  A call from a point (`Program.callAt`) finds its candidates by unqualified lookup, argument-dependent lookup when it applies, and for an object the call operators of its class.
  The member call at the operation object's constraint stays the oracle of [expression-depth](#expression-depth), since a constraint's probe is an expression; `Program.memberCallAt` computes a member call on the fragment's members.

---
- 2026-10-25 — Phase 15 planned: a class template's scope is a class scope ([basic.scope.class]/1), the same `.class n` step a class's members use, and a specialization's members are what that scope declares with the specialization's arguments substituted.

## ranking-fidelity

**Question:** Is implicit conversion ranking a parameter or a modelled mechanism?
**Status:** DECIDED 13 October 2026.
Confirmed 17 October 2026 by the separability theorem.
**Decision:** A parameter for the core theorems.
Dispatch is user-written, so constraint exclusion, `if constexpr` chains and priority tags will all occur.
One concrete ranking, covering priority tags and reference binding, is supplied so the model can say which styles are safe.
**Log:**

- 2026-10-13 — Decided.
- 2026-10-17 — The concrete ranking is `Program.ranking` in `Overload/Ranking.lean`: identity and derived-to-base conversions, direct reference binding, and the tiers of [over.ics.rank]/3.
  The emitted call cases are computed with it, and every compiler agrees on the eleven cases that exercise it.
  Separability holds for any two rankings, with no hypothesis on either (`separability`), so the parameter costs the core theorems nothing.
  `identityRanking` stays for the unit tests.

---

## missing-instance

**Question:** Is a missing instance a soft failure or a hard error?
**Status:** DECIDED 13 October 2026.
**Decision:** Soft, by construction.
The default instance is `std::false_type`, so lookup always succeeds and absence is checkable.
The stability theorem and the step-order lemma still have to confirm that nothing else on the path fails hard.
**Why:** Probe variant D compiles and selects correctly on both compilers (`probes.md`).
**Log:**

- 2026-10-13 — Decided.
- 2026-10-15 — The encoding in `src/smd/overload/encoding.hpp` spells it: the primary `functor<T>` is `std::false_type`, and the operation object is constrained on `has_instance_v`.
- 2026-10-16 — Corrected to match beman.transpose: the operation object is constrained on the call through the instance, `requires { TC.fmap(...) }`, not on `has_instance_v`, and `derive_functor` inherits `Impl` protected.
  Soft failure still holds by construction, because `std::false_type` has no `fmap`.
- 2026-10-16 — Confirmed by theorem: `fmapObject_outcome` shows that a missing instance makes the operation object's deduction fail softly, and only an ambiguous lookup fails hard.

---

## instance-inheritance

**Question:** May instance types for related typeclasses be related by inheritance?
**Status:** DECIDED 17 October 2026.
**Decision:** Allowed.
Inheritance between instance types is a choice an implementer can make, and the model treats it as one.
The work is to find the problems it causes and say, for each, whether it is a matter of education, an obligation on someone, or a bug to fix.
**Why:** The point of the work is to state what a typeclass implementer owes.
Forbidding inheritance would only be worth it if it were harmful, and it would then need a technical means of enforcement, which is unlikely to exist.
So it is allowed, and its consequences are harvested as obligations (`obligations.md`): exact-type use, and superclass coherence.
**Decided by:** the author.
**Facts recorded 13 October 2026:** The relation varies by kind and may vary within a kind, since not every Functor is an Applicative and a type may admit more than one instance.
Where a relation exists it runs from the stronger class to the weaker.
A Monad instance offers `as_functor`, which returns `derive_functor<M>`, a fresh type that supplies the Functor operations from the Monad ones.
**Log:**

- 2026-10-13 — Opened.
- 2026-10-15 — Leak 4 (constant-parameter conversion) is live under C++26 per the probe verdicts: a derived instance supplied as a literal template argument for a base-typed constant parameter is sliced and identified with the base value.
  The exact-type obligation now covers constant parameters as well as function parameters.
- 2026-10-17 — Evidence for an answer, not a ruling.
  Inheritance erasure is proved for the model's fragment (`inheritance_erasure`).
  Erasing the base classes of a set of instance types changes no call that uses every class erasure touches at its exact type.
  Outside that fragment erasure changes outcomes (`erasure_needs_exact_type`, `rank_beats_refinement`).
  Superclass coherence is a law, since a retrieved Functor and the canonical one are different template arguments (`superclass_identity`).
  The proposed answer is the plan's guidance: inherit if you like, but never name an instance type in a signature, and keep a retrieved superclass instance law-compatible with the canonical one.
  Two gaps remain before it can be settled.
  Deduction from a derived class (leak
  2) is not modelled, and neither is access to the protected base that `derive_functor` uses.
     Update the same day: leak 2 is now modelled and is a theorem (`derived_class_deduction`), and erasure asks that no argument of a touched class be deduced from as a derived class.
     Access to a protected base is the gap that remains. beman.transpose relates no two instance types by public inheritance: `derive_monad` grows only the Functor basis, and `as_functor` returns `derive_functor<M>`, which has `M` as a protected base.
- 2026-10-17 — Decided by the author: allowed.
  The known problems are leak 1 (rank beats refinement), leak 2 (deduction from a derived class), leak 3 (two paths to the superclass) and leak 4 (constant-parameter slicing), all recorded as obligations.
  Access to a protected base is still unmodelled, and is the next place to look for a problem.
- 2026-10-17 — Access is modelled (`Overload/Access.lean`).
  A protected base, as `derive_functor` has, does not hide the implementation from overload resolution: ranking ignores access, deduction from a derived class goes through the base, and a selected conversion to it makes the call ill-formed (`protected_base_selected_ill_formed`, `protected_base_deduced_ill_formed`).
  It is the exact-type obligation again, with the implementation's types among those a signature must not name.
- 2026-10-21 — Phase 10 makes leak 4 a theorem: a derived value supplied for a base-typed value parameter is sliced to the base subobject, and the two name one specialization (`slicing_identifies`).
  A reference parameter denotes the object, so the library's `const auto&` parameters are what closes the leak (`reference_keeps_identity`).
- 2026-10-23 — Leak 5, conversion between instance types, is planned as phase 11 (`plan.md`).
  It is the leak the encoding avoids by design: refinement is a concept on the shape and a retrieval function, never a converting constructor, and the phase's theorems say what a converting constructor would cost.
- 2026-10-23 — Leak 5 is theorems (`Overload/Typeclass/Conversion.lean`): a conversion fires at no deduced parameter (`conversion_invisible_to_deduction`), loses by rank where a signature names an instance type (`conversion_loses_rank`), makes two such signatures ambiguous (`converting_sites_ambiguous`), yields a temporary the pinning routes refuse and the value route identifies (`converted_instance_temporary`, `value_route_identifies_converted`), and does nothing at all when explicit (`explicit_conversion_dead`).
  The obligation is refinement by shape (`obligations.md`).

---
- 2026-10-26 — Phase 15's derivation-base stage declares `derive_functor<Impl>` as the class template it is, with its constrained member templates and its protected dependent base (`Overload/Typeclass/Derivation.lean`).
  Leak 2's program is unchanged: deduction from a derived class reads the base's name and arguments, never its members, so `derived_class_deduction` stands as stated.

## termination-condition

**Question:** Which restriction on instance requirements guarantees lookup terminates?
**Status:** DECIDED 13 October 2026.
**Decision:** Structural decrease on the type being served.
No current instance depends on a larger type and there is no reason to support one.
Exhausting instantiation depth is treated as a mistake by the author, not a case the model admits, so there is no fuel and no depth outcome.
**Log:**

- 2026-10-13 — Decided.

---

## single-tu

**Question:** When does the model admit more than one translation unit and points of instantiation?
**Status:** DECIDED 13 October 2026.
**Decision:** After phase 6, as phase 8.
Different units making different choices is expected, and is ill-formed with no diagnostic required for a reason.
Phase 8 tests the conjecture that such divergence lands in different resolved functions, not in one function with two meanings.
**Why:** The standing assumption hides the real coherence hazards of C++.
It is written down as a tagged predicate so a later phase can remove it.
**Log:**

- 2026-10-13 — Decided.
- 2026-10-15 — `Overload.SingleTranslationUnit` carries the tag; it is the predicate `Program.declaredBeforeUse`.
- 2026-10-17 — How phase 8 models what cannot be said, decided by the author.
  The model does not give a meaning to a program with two contrary definitions of one entity.
  A program becomes a list of translation units, each resolved on its own as now.
  The fourth outcome is a verdict about the program, not a substitution outcome: ill-formed, no diagnostic required, naming the rule and the use, and nothing more. divergence-separation compares what two units resolve.
  Where the instance is a template argument, the units have different specializations, which is fine.
  Where it is looked up inside the function, they name one specialization with two meanings, and the verdict cites the rule.
  "Whereof one cannot speak, thereof one must be silent."
- 2026-10-17 — `Program.declaredBeforeUse` is restated: no instance of a typeclass is declared at or after a use of its lookup.
  It no longer depends on the lookup being declared.
  For one unit it is what keeps every use free of a verdict (`verdicts_single`).
- 2026-10-20 — Phase 9 adds a fourth verdict, for a dependent call whose definition and instantiation contexts miss a better-matching overload in an associated namespace ([temp.dep.candidate]/1), and a fifth for one entity with two definitions ([basic.def.odr]/16), which `operation_object_not_separated` reports in prose today.
  `reachable` is to cite [temp.spec.partial.general]/7, the sentence it transcribes.
- 2026-10-20 — The fourth verdict is in (`IllFormedNdr.dependentCandidate`, `Units.dependentVerdicts`, `Units.allVerdicts`).
  The instantiation context of a dependent call is the end of its unit, as `laterInUnit` already takes it, and the units compared are the program's.
- 2026-10-20 — The fifth verdict is in (`IllFormedNdr.odrMismatch`, `Units.odrVerdicts`), and `odr_verdict_implies_verdict` shows it is never the first: the verdicts of phase 8 already cover a lookup two units instantiate differently.
- 2026-10-22 — A sixth verdict, for [temp.point]/1: a dependent call's specialization has a point of instantiation after each namespace-scope declaration that refers to it (`Decl.refersTo`) and one at the unit's end (`Program.instantiationPoints`); its lookup runs from the first point ([module.context]/5), and a call that resolves differently at two of its points is `IllFormedNdr.laterCandidate` ([temp.point]/7).
  A program with no referring declaration has the one point it always had (`pointVerdict_unreferenced`).
  GCC and Clang fix the meaning at the first point too, which is one of the readings the verdict allows.

---

## test-oracle

**Question:** Which compilers are the oracle, and how is a disagreement recorded?
**Status:** DECIDED 13 October 2026.
**Decision:** The suite runs locally, so the primary oracle is current GCC and Clang.
MSVC and EDG are consulted through Compiler Explorer for the hand-written probes and for any case where the two primaries disagree.
A disagreement is filed as a finding against the cited sentence, never resolved by majority, and a failure to build an in-scope example counts as a disagreement.
**Log:**

- 2026-10-13 — Decided.
- 2026-10-15 — `scripts/differential.sh` compiles every emitted program with each compiler and fails on a disagreement unless it is listed in `differential/known-disagreements.txt`; findings go in `findings.md`.
- 2026-11-11 — The object model's oracle is constant evaluation: a trace is spelled as a `constexpr` function under a `static_assert`, well-formed exactly when the machine gives it defined behaviour with no erroneous behaviour ([expr.const.core]/2).
  It reaches `std::launder`, `std::construct_at`, `std::destroy_at`, unions and uninitialized reads, and not `std::start_lifetime_as`, `reinterpret_cast`, `malloc`, `memcpy` or placement `new` before C++26.
  Six disagreements on the first seventeen cases, all the evaluators' (`findings.md`).

---

## citation-granularity

**Question:** Does a citation name a paragraph or a sentence?
**Status:** DECIDED 13 October 2026.
**Decision:** The sentence, using the draft's own sentence anchors, with the draft commit recorded once for the whole development.
**Log:**

- 2026-10-13 — Decided.
- 2026-10-15 — The attribute accepts `stable.name#para` as well as `stable.name#para.sentence-n`; a paragraph-level citation is for a rule that transcribes a list the paragraph holds as a whole, such as the bullets of [temp.type]/2.
- 2026-10-23 — The attribute takes several citations in one role, `@[std rule "a" "b"]`.
  A parametric attribute keeps one parameter per declaration, and two `std` attributes in one list had kept only the last (`findings.md`).

---

## p3606-mode

**Question:** Does the model transcribe the C++26 text, under which deduction runs for every template candidate, or the P3606 rule, under which a perfect non-template match suppresses it?
**Status:** DECIDED 21 October 2026, as to the model.
The question of what the Standard will say stays open at WG21.
**Decision:** Both.
The model keeps the P3606 rule as the `.p3606` mode of `Overload.Mode` beside the text's `.text`, which stays the default, and the theorems that say where the two differ stay.
Neither mode is removed while the proposal's wording is unsettled.
**Why:** The question is open in the committee, not here, and the two readings are interesting exactly where they differ: the step-order hazard, the [temp.constr.atomic]/3 example, and the two widths of the shortcut that GCC and Clang ship.
A model that carried one reading would lose the comparison that made those findings.
**Decided by:** the author.
**Log:**

- 2026-10-13 — Opened.
- 2026-10-16 — The two emitted step-order cases are the first entries in `differential/known-disagreements.txt`, for GCC.
  The switch is not yet in the model; `deduceTemplate` transcribes the text.
- 2026-10-16 — The switch exists: `Overload.Mode`, `.text` or `.p3606`, on `generate` and `resolve` in `Overload/Resolution.lean`.
  Under `.p3606` a non-template candidate that is a perfect match suppresses deduction for every template candidate.
  "Perfect match" is the model's reading of a proposal whose wording is not settled, so `perfectParam` carries this entry's tag: the parameter type is the argument's own type, with its value category for a reference parameter, and no default argument is used.
  The theorems `generate_agree_of_no_perfect`, `generate_p3606_suppresses` and `generate_differ_implies_perfect` say the modes differ exactly when a perfect match exists, and then only in that templates are never deduced.
  GCC 13 compiles the two emitted hazard cases, as the P3606 mode predicts, but rejects the draft's [temp.constr.atomic]/3 example, which the P3606 mode also predicts well-formed: GCC's shortcut is narrower than the rule as read here (`findings.md`).
  Default stays `.text`.
- 2026-10-16 — Clang 21 to 24 compile all three cases, the [temp.constr.atomic]/3 example included, so Clang's shortcut is the rule exactly as `.p3606` reads it, and GCC's is narrower.
  Clang 18 to 20 follow the text.
  The question of what "perfect match" suppresses now has two shipping answers (`findings.md`).
  Default stays `.text`.
- 2026-10-20 — Once phase 9 computes the candidate set, the perfect match of `.p3606` ranges over the declarations lookup found, which for a call of an object are its non-template call operators.
  That is the reading of "candidate" the proposal uses; nothing in the mode changes.
- 2026-10-21 — Decided by the author: the switch stays, with both modes, because the proposal is still open and the difference is what is interesting.
  Which mode the Standard ends up with is logged here when P3606 or its successor is adopted or rejected.

---

## repository

**Question:** Name, host, licence and REUSE adoption for the development.
**Status:** DECIDED 15 October 2026.
**Decision:** `overload`, at github.com/steve-downey/overload, generated from the steve-downey/example Copier template so that the C++ side keeps the same Makefile, CMake, pre-commit and CI conventions as the rest of the author's projects.
Licence Apache-2.0 WITH LLVM-exception, as every SPDX header says.
REUSE adoption: SPDX headers on every source file now; a `REUSE.toml` and `LICENSES/` directory when the first file arrives whose licence differs.
**Why:** One word, like the sibling repositories.
The Copier origin is recorded in `.copier-answers.yml` so `copier update` can pull template changes later.
**Log:**

- 2026-10-15 — Decided.

---

## toolchain-pin

**Question:** The Lean 4 release and Batteries revision, and the commit of the cplusplus/draft repository that stands for the C++26 text and anchors every citation.
**Status:** DECIDED 15 October 2026.
**Decision:** Lean `leanprover/lean4:v4.35.0` (`lean-toolchain`), Batteries `v4.35.0` (`lakefile.toml`, `lake-manifest.json`).
The draft pin is recorded once, in `Overload.Std.draftPin`, and reported by `lake exe citations --pin`; see [draft-pin](#draft-pin).
**Why:** The latest stable release of each on the day the repository was created.
The draft pin lives in Lean rather than in a side file so that the citation index, the drift check and the installed C++ package (`overload::draft_pin()`) cannot disagree about it.
**Log:**

- 2026-10-15 — Decided.

---

## explicit-instance-routes

**Question:** Which ways of supplying an instance other than canonical lookup does the model cover?
**Status:** DECIDED 16 October 2026.
**Decided by:** the author.
**Decision:** Both.
First the library as written: the operation object with its `const auto &` instance parameter, the user-side pinning pattern, and the by-value trailing argument.
Then the plan's three routes, as alternative designs, so the guidance can compare them.
**Why:** The library is what the theorems have to be about.
The plan's routes are designs someone might adopt, and the inheritance guidance is stronger when it can say which of them a leak depends on.
**Facts recorded 16 October 2026,** from beman.transpose (the typeclass repository's `include/beman/transpose/`):

- Each named operation is its own operation object (`fmap`, `replace`, `bind`, `join`, and the applicative and fold objects), and each object has one `operator()`.
  It looks the instance up through a trailing `const auto &TC` constant template parameter defaulted to the lookup, constrained on the call through `TC`.
  There are no overloads between routes, no priority tags and no rank types.
  The library's own comment calls naming `TC` explicitly "a curiosity, not an API".
- What the plan called the three routes appear as patterns, not as overloads.
  An instance can be called directly (`tc.fmap(f, v)`).
  User code can pin one through its own `const auto &` constant template parameter defaulted to the lookup.
  A few objects take one by value as a trailing function argument: `traverse` takes a `POLICY` that defaults to the applicative lookup and is constrained by `applicative_object_for`, and `fold_map` and `combine_all` have an extra-arity overload taking a monoid.
  Library-provided instances take others as type template parameters and default-construct them (`lifted_monoid`, the Kleisli monoid).
- Constant template parameters for instances are references bound to the `inline constexpr` lookup variables, never structural values.
  Instance types are empty.
  Monoids may carry state, and are passed by value only.
- No instance is conditioned on another instance at a subterm, so lookup never recurses.

**Log:**

- 2026-10-16 — Opened.
  The plan's argument-identity suspect, leak 4 and the structural-identity obligation assume instances are passed as structural values.
  The library passes them as references, so template argument identity is the identity of the referenced object ([temp.type]/2 for references), not value equivalence.
  The model's `Val` covers values only.
- 2026-10-16 — Decided.
  The model gains `Ty.ref`, a reference constant template argument whose identity is the designated object, and `Ty.removeCvref`.
  The operation object is emitted and computed as four call cases (`op_object_*` in `Overload/Typeclass/Emit.lean`).
- 2026-10-17 — The two user-side routes are modelled.
  Pinning is `pinTemplate`, after `fmap_plus_one` in the library's `examples/transpose/lookup_modes_example.cpp`, with an instance object outside lookup (`Decl.object`) to pin.
  The by-value route is `byValueObject`, `traverse`'s `POLICY` reduced to `fmap`, with `Ty.typeOf` for `std::remove_cvref_t<decltype(...)>` and an atomic shape constraint in place of `applicative_object_for`.
  Nine emitted cases (`pin_*`, `by_value_*`).
  The plan's three routes remain.
- 2026-10-17 — The plan's three routes are modelled as an alternative design: `valueRoute`, `typeRoute` and `argumentRoute` in `Overload/Typeclass/Routes.lean`, beside the canonical object in one overload set, as eight emitted call cases (`routes_*`).
  Call cases gain explicit template arguments.
  Non-template functions in a call with explicit template arguments are out of the fragment; no case has one.
- 2026-10-21 — Phase 10 gives the routes' constant parameters their conversion: `valueRoute`'s `auto` takes the argument's own type, and a derived instance value and the base's own are one specialization under a base-typed parameter (`slicing_identifies`); `pinTemplate`'s reference denotes the object (`reference_keeps_identity`).

---

## scope-syntax

**Question:** How do scopes enter the program syntax?
**Status:** DECIDED 20 October 2026.
**Decision:** A scope is a field.
Each namespace-scope declaration (`Decl.function`, `Decl.functionTemplate` through `FunctionTemplate`, `Decl.class`, `Decl.classTemplate`, `Decl.object`) carries `scope : Scope := []`, a path of namespace and class steps from the global scope outward in.
A member function is a function whose scope ends in its class; `Decl.class` gains no member list.
An object carries the name of its class, so a call on it has a scope to search for `operator()`.
The program stays a flat list, lookup is a layer in front of `resolve`, and the found declarations are handed to the existing resolution with `Candidate.index` their position in the found list, as `generate` numbers candidates today.
**Why:** Counted against the sources on 20 October 2026: eleven pattern sites on `Decl.function`, fifteen on `Decl.functionTemplate`, five on `Decl.class`, two on `Decl.object`, two exhaustive matches, eight inductions on the candidate list and none on the program, and about fifteen theorems that reason positionally on the flat list (`declaredBeforeUse`, `stability`, the verdicts of `Units`, `call_stability_unit`).
A field with a default leaves every program literal, every induction and every positional theorem as it is.
A nesting constructor `Decl.namespace (decls : Program)` breaks the positional theorems and makes every new structural proof a nested recursion.
A side table or enter-and-leave markers make a declaration's scope a function of its prefix, so every insertion lemma would need a balanced-markers hypothesis.
A member list on `Decl.class` is a nested inductive again and breaks `eraseBases`, `directBases` and `allBases`.
**Decided by:** the author, on the design review of 20 October 2026.
**Facts recorded 20 October 2026:** an omitted trailing default field in a Lean pattern elaborates to the default value, not a wildcard, so `| .function _ _ => true` is false on a namespaced function.
Every existing match on a declaration therefore gets an explicit placeholder, and a guard checks that a namespaced function is seen, because the compiler will not say.
**Log:**

- 2026-10-20 — Decided.
- 2026-10-20 — Landed.
  `ScopeStep`, `Scope` and the fields are in `Overload/Program.lean`; every existing program literal, proof and emitted case is unchanged, as the counts predicted.
  One correction on the way: two declarations are one entity only when they also declare the same kind (`sameEntity`), or an object and a function of one name would merge instead of conflicting.

---

## integer-widths

**Question:** What are the ranges of the fragment's integer types?
**Status:** DECIDED 21 October 2026.
**Decision:** LP64 with `char` signed: `bool` 0 to 1, `char` and `signed char` 8 bits, `short` 16, `int` 32, `long` and `long long` 64, and the unsigned types to match.
`bool` is an integer type ([basic.fundamental]/11) with that range, so a conversion to it from a constant other than 0 or 1 is narrowing, which is what GCC and Clang do.
**Why:** The Standard fixes only minimum ranges and leaves the widths implementation-defined ([basic.fundamental]/4).
The draft's own example assumes `signed char` cannot represent 1000, and the emitted cases are compiled on LP64 platforms.
The table is `Overload.integerTypes`, tagged with this entry; a compiler that treats a `bool` target otherwise is a finding, not a change to the table.
**Decided by:** the author, on the plan of 21 October 2026.
**Log:**

- 2026-10-21 — Decided.
- 2026-10-21 — Landed: `Overload.integerTypes` carries this tag.
  The emitted cases for `bool`, `unsigned` and `long` targets agree with GCC and Clang.

---

## value-typing

**Question:** Does a constant template argument value carry its type?
**Status:** DECIDED 21 October 2026.
**Decision:** No. `Val` stays an untyped tree.
The source type of an explicit value is the literal's by [lex.icon]/3 for an integer, `bool` for a `bool`, and the class for a class value (`Val.sourceType`).
Deduced values are not converted and not typed: [temp.deduct.type]/20, which requires the type of a deduced `i` to equal the parameter's type in the specialization it was deduced from, stays uncovered.
**Why:** Typing `Val` would reach into every deduction proof for a rule the typeclass encoding never exercises: its constant parameters are references to the lookup variables and `auto`, and the explicit-instance routes pass class values.
Out of the fragment for the same reason: floating-point values, pointers and pointers to members, arrays, enumerations, unions, closure types, user-defined conversions and converting constructors, braced-init-lists, `decltype(auto)` parameters.
**Decided by:** the author, on the plan of 21 October 2026.
**Log:**

- 2026-10-21 — Decided.
- 2026-10-21 — Landed: `Val.sourceType` and `literalType` in `Overload/Arguments.lean`.
  `narrowing_constant` is the reason the typing is not missed: for a constant, the source type decides nothing the value does not (`findings.md`).
- 2026-10-24 — Phase 14 restates the class value: a `Val.obj` lists the class's elements, bases then members ([dcl.init.aggr]/2), and `Program.uniqueValue` is `Option Val`, some only for a class whose elements are all classes with one value.
  With a scalar or reference element a class has as many values as the element, and the result a converting constructor gives for one is a value the model cannot compute: `candidateInitializer` answers none, which `convertArg` reports as a soft failure, and `Env.initializer` is the oracle a layer above supplies, as phase 11 first planned.
  The library's instance types have no members and keep their one value (`instance_is_aggregate`).
- 2026-10-23 — User-defined conversions and converting constructors leave the out-of-fragment list: phase 11 models them as declarations by type (`user-defined-conversions`), and the copy-initialization of a class-typed constant parameter through one is a case of `convertArg`.

---

## user-defined-conversions

**Question:** How are converting constructors and conversion functions represented, when the fragment has no expressions?
**Status:** DECIDED 23 October 2026.
**Decision:** As declarations.
`Decl.converting cls conv` declares for a ground class a single-argument constructor by its parameter type or a conversion function by its target type, each with its `explicit` flag ([class.conv.ctor]/1, [class.conv.fct]/2, /4).
The initialization context is a flag, `Init`, copy or direct: a call argument and a candidate initializer are copy-initialization ([dcl.init.general]/13), and direct-initialization exists only as the contrast that admits explicit candidates ([over.match.ctor]/1).
The value a converting constructor gives a class-typed constant parameter is the environment's candidate-initializer oracle, `Env.initializer`, which the program computes as the class's one value: a class value in the fragment lists its base subobjects and nothing else, so no constructor body is needed (`findings.md`).
Out of the fragment: constructor templates and conversion function templates ([over.ics.user]/3), conversion functions returning a reference, list-initialization and aggregates, the ellipsis sequence, conversions to non-class types other than the identity, virtual conversion functions, and access to a conversion.
**Why:** The questions the phase answers are about viability, rank, deduction and identity, and each is decided by the types and the `explicit` flag alone.
A separate declaration keeps the flat program and every match on `Decl.class`.
Casts are expressions and stay out with the rest of the expression language (`expression-depth`); what `explicit` does is a property of the initialization context, which the flag carries.
**Decided by:** the author, on the plan of 23 October 2026.
**Log:**

- 2026-10-23 — Decided.
- 2026-10-23 — Landed, in six stages merged the same day.
  `Decl.converting`, `UserConv`, `Init` and `Program.userConversions` in stage 2; `Ics`, `Program.ics`, `IcsForms`, `ics_iff`, `betterIcs`, `BetterIcs` and `betterIcs_iff` in stage 3, with the ranking brought forward from stage 4 because `Program.ranking` needs it; the ambiguous-sequence check in `Program.call`, `standard_beats_user_defined` and eleven emitted cases in stage 4; `Program.candidateInitializer`, `deduction_ignores_conversion`, `explicit_never_implicit` and `conversion_identifies` in stage 5; `Overload/Typeclass/Conversion.lean` in stage 6.
  Two departures from the plan: no `Env.userConvert`, since the candidate initializer is computable (above), and a correction to phase 10, a value for a placeholder reference parameter now refused (`findings.md`).
  `inheritance_erasure` gained the hypothesis that the program declares no user-defined conversion, harvested as the refinement-by-shape obligation.

---

## function-types

**Question:** Does `Ty` get function types?
**Status:** DECIDED 24 October 2026.
**Decision:** Yes, one constructor, `Ty.fn params ret`, with `params` a `nil`/`cons` chain ([basic.compound]/1).
Deduction treats it structurally, as `spec`; the forms `T()` and `T(T)` of [temp.deduct.type]/8 are in scope already.
Functions keep the return type they have (`FunctionTemplate.ret`, defaulting to `void`), and `Decl.function` gains one.
No pointer-to-member types, no noexcept in the type, no ref-qualifiers.
**Why:** `is_invocable`, `is_function`, a compound requirement's return-type-requirement and the primary type categories all need a function type to name, and a trait fragment without one would answer `is_function` by fiat.
The change touches every induction over `Ty`, so it is made first in phase 12, while nothing depends on it, and once.
**Decided by:** the author, on the plan of 24 October 2026.
**Log:**

- 2026-10-24 — Decided.

---

## special-member-fragment

**Question:** Which of the special member function rules are in the fragment?
**Status:** DECIDED 24 October 2026.
**Decision:** The six kinds of [special]/1 for classes with public non-static data members and public bases: implicit declaration and its suppression ([class.default.ctor]/1, [class.copy.ctor]/6, /8, [class.copy.assign]/2, /4, [class.dtor]/2), the parameter form ([class.copy.ctor]/7, [class.copy.assign]/2), defined as deleted ([class.default.ctor]/2, [class.copy.ctor]/10, [class.copy.assign]/7, [class.dtor]/7), triviality ([class.default.ctor]/3, [class.copy.ctor]/12, [class.copy.assign]/9, [class.dtor]/8), eligibility ([special]/6), explicitly defaulted and deleted ([dcl.fct.def.default]/1, /5, [dcl.fct.def.delete]/1, /2), const-default-constructible ([dcl.init.general]/7) and the usable candidate ([over.match.general]/4).
A user-declared special member is a declaration by kind, body and the `const` of its parameter; it is public and unconstrained.
Out: unions and anonymous unions, variant members, arrays, bit-fields, virtual functions and virtual bases, inherited constructors and using-declarations, exception specifications, constexpr-suitability, the by-value copy assignment operator, ref-qualifiers and explicit object parameters, `volatile`, and the access of a user-declared special member.
**Why:** Every deletion rule is a rule about a member or a base subobject, decided by overload resolution over the subobject's class and the usable-candidate check, which the model has.
What is out is either a kind of entity the fragment lacks (unions, arrays, virtual functions) or a property of a function the fragment does not carry (exception specifications, constexpr).
A private copy constructor was the idiom for an uncopyable class before `= delete`; the fragment keeps `= delete` and leaves access on special members for a later question.
**Decided by:** the author, on the plan of 24 October 2026.
**Log:**

- 2026-10-24 — Decided.

---

## trait-residue

**Question:** Which type traits does the model compute, and which stay with the oracle?
**Status:** DECIDED 24 October 2026.
**Decision:** Computed, as `Program.trait`: the primary and composite categories the fragment inhabits ([meta.unary.cat]/3, [meta.unary.comp]/2, by [basic.types.general]/6, /7 and [basic.compound]/1), with the uninhabited ones false; `is_const`, `is_same`, `is_base_of`; `is_convertible` ([meta.rel]/6); `is_constructible` and its default, copy and move forms ([meta.unary.prop]/9); `is_assignable` on class types and its copy and move forms; `is_destructible`; the `is_trivially_` forms; `is_trivially_copyable` and `is_standard_layout` ([class.prop]/1, /2); `is_empty`; `is_invocable` and `is_invocable_r`.
The transformations `remove_const`, `remove_reference`, `remove_cvref` and `add_lvalue_reference` are functions on `Ty`.
Residue, as `Constraint.atomic` strings for the oracle: the `is_nothrow_` forms, `is_aggregate` and `is_implicit_lifetime`, `is_swappable`, `has_unique_object_representations`, layout compatibility and alignment, `is_signed` and `is_unsigned`, assignment to non-class types, and any expression that is not a call.
**Why:** A trait is computed when its defining paragraph is a rule about types, special members or a call the model already decides, so that its answer is a theorem of those rules and is differentially tested against the compilers' own trait.
A trait stays with the oracle when it needs a property the fragment does not carry.
The residue is named so that a constraint written with it is visibly an assumption.
**Decided by:** the author, on the plan of 24 October 2026.
**Log:**

- 2026-10-24 — Decided.
- 2026-10-24 — Stage 4 landed, `Overload/Traits.lean`.
  One more residue: `is_invocable` of a class callee, since the call on an object is resolved above the environment that answers traits; a function type or a pointer to one is computed.
  The environment answers a trait atom from the program (`Env.ofProgram`'s `traits`, default `Program.trait`), and `inheritance_erasure` takes the trait oracle as a parameter.
- 2026-10-25 — Compound and nested requirements landed.
  One residue of the same kind: whether a braced initialization `T{args}` is potentially throwing, which a compound requirement's noexcept-specifier asks.
  For a call the answer is the selected function's exception specification and its parameters' initializations ([except.spec]/6); for a braced initialization the model answers softly, so `{ T{} } noexcept;` makes the requires-expression `false`.
- 2026-10-25 — The class-callee residue of 2026-10-24 is closed.
  `Env.fullWithin` answers `is_invocable` and `is_nothrow_invocable` of a class callee one level down, as it answers a requires-expression: the call on the object over the class's call operators (`Program.objectInvoke`, [func.require]/1, [over.call.object]/1), in the environment below (`Program.traitAbove`).
  The base environment, `Env.ofProgram`, still answers it softly, so a trait of a class callee nested deeper than the program is long is not satisfied.
  Still residue: surrogate call functions ([over.call.object]/2), and a class template specialization as callee, because the fragment has no class template members and the trait inherits that.
- 2026-10-25 — Surrogate call functions are in ([over.call.object]/2, `Program.surrogates`), and with them the implied object argument: a call on an object resolves over its call operators carrying their implicit object parameter, `const X&` for the fragment's const members ([over.match.funcs.general]/2 to /4, `Decl.withImplicitObject`), and its surrogates, with the object first in the argument list ([over.call.object]/3, `impliedObject`; `declval<Fn>()` for the trait).
  A member call `obj.f(args)` still leaves the object out.
  That the implicit object parameter changes no resolution over const call operators alone is stated as a target theorem, not proved; the concrete programs decide it.
  Still residue: conversion functions declared in a base class, which neither the sequences nor the surrogates see, and the fragment's want of class template members, which a specialization callee inherits.
- 2026-10-25 — The two notes above first said "a class template specialization as callee", a symptom.
  The cause is that the fragment has no class template members, so a specialization has no call operators to find.
  Phase 15 is the plan to give it them (`docs/plan.md`, phase 15); the residue closes when its specialization-lookup stage lands.
- 2026-10-26 — Closed.
  Phase 15's specialization-lookup stage keys the member search by type and instantiates the template's declarations for a specialization, so `classCallee` returns the type and `is_invocable` of a specialization callee is the call on the object through its call operators and surrogates (`specialization_callee_invocable`).
  Still residue: conversion functions declared in a base class.
- 2026-12-06 — Phase 18, stage [scalar-trait](plan.md#scalar-trait): `reference_constructs_from_temporary` between two different scalar types is computed, and is no longer residue.
  `standardConversion` gives the promotion or conversion of [conv.prom] to [conv.bool] from one scalar type to another, and the trait is true when there is one and the reference binds a converted initializer.
  The fragment gained the three standard floating-point types for it, as types with a category and no values.
  Still residue for this trait: two different pointer types, which need a pointer or qualification conversion, and the two spellings `unsigned` and `unsigned int` of one type, which the table lists separately.

---

## value-nature

**Question:** How does the model speak of value and reference semantics as properties of a type, when the Standard has no term for them?
**Status:** DECIDED 24 October 2026.
**Decision:** As definitions and theorems, never rules.
`Program.valueNature c` holds when every special member of `c` is defaulted and non-deleted; `Program.referenceMember c` when some subobject, through class-typed members and bases likewise, is of reference type or `const` type, a `const` member of class type included.
`value_nature_iff` connects them for every class whose special members are the rules' own (`Program.implicitClass`): one that declares no special member and no conversion, whose class-typed subobjects are such classes to any depth; `value_nature_flat` is the case without class-typed subobjects.
The author's names for the two natures, data and codata, appear in the docs; the Lean names are `valueNature` and `referenceMember`, and no `@[std rule]` cites a sentence for either, since none exists.
A pointer is data: a scalar, trivially copyable, deleting nothing.
Its codata aspect, aliasing of the pointee, is a property of the object model, which the fragment does not have, and the model does not state it.
**Why:** The Standard renders the idea exactly, through the deletion rules for reference and `const` members and their propagation through subobjects, so a theorem says what a rule would have to invent.
Naming the limit at pointers keeps the model from claiming a semantics it cannot check.
**Decided by:** the author, on the plan of 24 October 2026.
**Log:**

- 2026-10-24 — Decided.
- 2026-10-24 — Stage 3 landed.
  A `const` member without a default member initializer deletes the default constructor as a reference member does ([class.default.ctor]/2 with [dcl.init.general]/7), so the reference nature is a reference or `const` member, not a reference member alone.
  Proved for flat classes (`deleted_flat`, `value_nature_flat`, `pointer_member_keeps_value_nature`).
- 2026-10-24 — Stage 6 landed.
  On the encoding's programs, an instance type with no data members has value nature and is trivially copyable, empty and standard-layout (`instance_shape_regular`), and one holding a reference is structural for the value route and not assignable (`reference_member_instance`): structural and value nature are different properties.
- 2026-10-25 — The general theorem landed.
  `implicit_deleted` is the induction over fuel: for a class whose special members are the rules' own, the copy assignment is deleted exactly when the class has a reference member, the destructor never, and with no reference member nothing is.
  It rests on seven lemmas, `resolveCtor_nullary`, `resolveCtor_lvalue`, `resolveCtor_rvalue_move`, `resolveCtor_rvalue_copy`, `resolveAssign_lvalue`, `resolveAssign_rvalue_move` and `resolveAssign_rvalue_copy`, which say what overload resolution over a class's implicit members selects for each argument a subobject supplies: the move member for an rvalue of the class, by [over.ics.rank]/3, and the copy member for an rvalue of the `const` class or when the defaulted move member is defined as deleted and so is not a candidate.
  `value_nature_iff` and `copy_assignment_deleted_iff` state the result at the program's fuel; `deletion_propagates` is the one-step form per kind.
  Two corrections to the definition on the way.
  A `const` member of class type counts as a reference member, since [class.copy.assign]/7 deletes the assignment through it as through a `const` scalar.
  The definition reads the potentially constructed subobjects rather than the members, so a base falls under the same clause.
  The theorem needs the declarations well-formed (`subobjectsWellFormed`: a base is a class type, a member's type has one `const` at most), which is a property of the program's shape and not a rule.
  Eleven emitted trait cases observe the propagation, the `const` class-typed member and the fallback to the copy constructor; GCC 15 and Clang 24 agree on all.

---

## semantic-requirements

**Question:** How does the model represent what a concept requires beyond its constraint, the semantic requirements of [res.on.requirements]/1 and the typeclass laws?
**Status:** DECIDED 24 October 2026.
**Decision:** As named statements nothing decides.
`Semantic` is a slug and a statement in words, cited at the paragraph that gives it where the Standard does; `Decl.semantic concept law` attaches one to a concept's specification.
`Laws := Semantic → List Ty → Prop` is the oracle, a hypothesis a theorem states, never a function the model computes.
`Program.models` is satisfaction of the concept's normal form and every law of its specification and of the concepts it is defined in terms of.
A case claims laws as it claims atomics, and `Program.modelVerdicts` gives the ill-formed-no-diagnostic verdict of [res.on.requirements]/2 at a use whose selected candidate's constraint names a concept that is satisfied with a law unclaimed.
`#owes decl` lists the laws in a declaration's closure.
The typeclass laws are `Semantic`s with their source in the statement and no citation, since the Standard does not state them.
No law is encoded as a decidable property.
**Why:** A law is a statement about values, and the fragment has no expressions to evaluate; encoding one as a predicate would be a second, unverified transcription of the same prose.
What the model can give is what the Standard's own framework gives: one name, one citation, the distinction between satisfying and modelling, and the verdict that says the compiler cannot catch the difference.
Listing which theorems owe which laws is what the obligations table was for; the audit makes the list a consequence of the proofs.
**Decided by:** the author, on the plan of 24 October 2026.
**Log:**

- 2026-10-24 — Decided.
- 2026-10-24 — Landed, in five stages merged the same day: `Semantic`, `Decl.semantic`, `Program.laws`, `Program.models` and the verdict in stage 2; the library's concepts with their laws in stage 3; the typeclass laws and `superclass_coherence_owed` in stage 4.
  The large normal forms are decided in the kernel (`decide +kernel`), resting on `propext` alone.
  The algebraic laws, excluded from the obligations table at the start, are its last section now.

---

## virtual-fragment

**Question:** Which of the virtual function rules are in the fragment?
**Status:** DECIDED 24 October 2026.
**Decision:** A member function is virtual, pure virtual or final by a field of its declaration, or by overriding a base's virtual function, which is correspondence of the declarations ([class.virtual]/1, /2); a destructor likewise.
Polymorphic and abstract classes, the final overrider along single inheritance, the ill-formed override of a `final` function and the `override` that overrides nothing, the loss of triviality, standard layout and emptiness, the unconstructible abstract class and the ill-formed by-value parameter of abstract type.
Out: virtual base classes and the unique final overrider across them, covariant return types, `final` on a class, the definition requirement of [class.virtual]/12, and the dynamic type: a call is resolved at the static type, where the derived class's override is what lookup finds.
**Why:** The traits and the special member rules need to know whether a class is polymorphic and which functions are virtual, which declarations decide.
What a virtual call does at run time is behaviour, and the model has none; what it selects at compile time is the lookup phase 9 already has.
**Decided by:** the author, on the plan of 24 October 2026.
**Log:**

- 2026-10-24 — Decided.
- 2026-10-24 — Stage virtual-functions landed, `Overload/Virtual.lean`.
  `Virt` has five values: `override` joined the planned four, since [class.virtual]/5, the `override` that overrides nothing, has nothing to check without it; a function declared `override` is virtual only through the function it overrides.
  The abstract-class checks rest on the normative rules the note [class.abstract]/3 points to: [basic.def]/5 for `is_constructible`, since `T t(args)` defines an object; [expr.call]/7 for the by-value parameter at a call; and [dcl.fct.def.general]/2 for `is_convertible`, whose test function is a definition with the destination as its return type.
  A pure destructor is in: it makes its class abstract, and a derived class's destructor overrides it without being pure.
  The virtual functions a class's objects have are computed as its final overriders, the class's own declared or overriding functions and the bases' no member overrides; with no virtual bases, two bases' functions of one signature are two final overriders of two subobjects, which is well-formed.

---

## exception-specification-fragment

**Question:** How are exception specifications represented?
**Status:** DECIDED 24 October 2026.
**Decision:** As a predicate on every function ([except.spec]/1): `noexcept : Option Bool` on each function-like declaration, `none` for no specifier, and `noexcept : Bool` on the function type.
A user-provided function without a specifier is potentially throwing; a destructor or a defaulted special member without one has the implicit specification of [except.spec]/7 to /9, decided through the operation resolution selects for each subobject, in the facts beside deletion.
The `is_nothrow_` traits are the base trait and the selected operation non-throwing.
Out: `noexcept` with a dependent expression, the `noexcept` operator, the throw-expression and the other potentially-throwing expressions, since the fragment's expressions are calls, and deallocation functions.
**Why:** The whole `is_nothrow_` family is one rule over the predicate, and the predicate's implicit cases are the special member machinery once more.
A constant `noexcept(true)` or `noexcept(false)` is what the fragment's declarations can carry; a dependent one is an expression.
**Decided by:** the author, on the plan of 24 October 2026.
**Log:**

- 2026-10-24 — Decided.
- 2026-10-24 — Stage exception-specifications landed.
  The implicit rule is `Program.throwingWithin`, beside `trivialWithin` and shaped like it, with the facts at the fuel below for the resolution and its own recursion for the subobjects' members; it is not a field of `Facts`, since deletion and triviality never consult it.
  A default member initializer is an expression the model does not have, so `Member` carries `throwingInit`, whether the initializer may throw, and the emitter spells one as a call to a potentially-throwing function.
  On the function type the specification is a `Bool`, and deduction requires the two to agree; the function pointer conversion of [temp.deduct.call]/4, by which a pointer to a `noexcept` function deduces against a parameter without one, is out of the fragment with the rest of the conversions on deduced pointers.
  `is_nothrow_swappable` with a `swap` the program declares is left to the oracle, since the call's lookup is above the environment.
  The destructor's case of [except.spec]/5, a `noexcept(false)` destructor overriding a virtual one, is not checked: `virtualsWellFormed` sits below the implicit specifications in the layering, and the fragment's destructors say `noexcept(false)` only to be found by the traits.

---

## aggregate-fragment

**Question:** Which aggregates and which aggregate initializations are in the fragment, and what is a class value?
**Status:** DECIDED 24 October 2026.
**Decision:** A class is an aggregate by [dcl.init.aggr]/1 on its declarations: no constructor declared, no protected base, not polymorphic, and every member public as the fragment has them.
Its elements are its direct bases then its members ([dcl.init.aggr]/2), and a class value, `Val.obj`, lists exactly those: the value is the aggregate.
Brace initialization from a list of argument types, with `{}` for the unlisted elements and a reference without an initializer a failure ([dcl.init.aggr]/4, /6); parenthesized aggregate initialization when no constructor is viable ([dcl.init.general]/15); value-initialization of a non-aggregate by its default constructor.
Out: arrays, designated initializers, anonymous unions, brace elision, inherited constructors.
`uniqueValue` and `candidateInitializer` hold for classes whose elements are classes with one value; a converting constructor's result for a class with scalar members is the environment's oracle.
**Why:** Phase 11's "one value per class" was true of classes without members and is false with them, and the aggregate's element list is what the model's values were already shaped as.
`T{}` and `T t;` differ for an aggregate with a `const` member, which phase 13 had merged.
**Decided by:** the author, on the plan of 24 October 2026.
**Log:**

- 2026-10-24 — Decided.
- 2026-10-24 — Stage aggregates landed, `Overload/Aggregate.lean`.
  One more exclusion: narrowing in list-initialization, since the initializers are types and narrowing is a property of a value.
  The simple requirement `T{args};` is its own requirement form, `Constraint.Requirement.braceInit`, since a requires-expression's expression is otherwise a call.
  Value-initialization of the elements a parenthesized aggregate initialization leaves out is `valueInit` ([dcl.init.general]/8): a scalar is zero-initialized, a class default-initialized by a usable default constructor, a reference cannot be.
  GCC 15's library has no `is_implicit_lifetime` (`findings.md`); Clang 24 agrees with the model on every case.

---

## class-template-members

**Question:** How does the fragment represent the members of a class template, and what does a specialization have?
**Status:** DECIDED 25 October 2026.
**Decision:** A class template has bases, possibly dependent, and its members, special members and conversions are declarations for the current instantiation, the class template's name followed by its head's parameters ([temp.dep.type]/1, [temp.decls.general]/2); its member functions and member function templates are declarations in its scope, which is a class scope ([basic.scope.class]/1).
A member template's own parameters follow the class's in the numbering ([temp.mem]/1).
A specialization has the template's member declarations with its arguments substituted, computed when the specialization is looked into and nowhere else ([temp.inst]/2, /3, [temp.mem.func]/2, [temp.res.general]/1), and its point of instantiation precedes the first declaration that refers to it ([temp.point]/4).
Out: explicit and partial specializations of class templates and their members ([temp.expl.spec]/6, [temp.spec.partial.member]/1), member definitions outside the class, static data members, member classes, friends, dependent names inside a template's own definition, the incomplete type of an undefined template, and the several points of instantiation of a member function specialization.
**Why:** The fragment's class templates were empty, so a specialization had no members for any search to find, and `is_invocable` of a specialization callee inherited that as residue.
The encoding's derivation base is a class template with constrained member templates and a dependent protected base, and the model stood in for it with a plain class and an oracle for the member call.
The substitution of the specialization's arguments into the template's declarations is what the Standard calls the implicit instantiation of declarations, and the fragment has no definitions, so it is the whole of instantiation.
The encoding's instances are partial specializations of a variable template, which the model has had since phase 1, so class template specializations other than the primary's have no consumer.
**Decided by:** the author, on the plan of 25 October 2026.
**Log:**

- 2026-10-25 — Decided.
- 2026-10-26 — Stage template-members landed.
  The specialization key (`Program.classKey?`) completes the argument list against the head by kind and default, and neither forms a default nor converts a constant argument: that is `validType`'s check, in the environment, and the member search below the environment needs only the arguments.
  A member of a class, with no arguments, is its declaration unsubstituted (`instantiate_ground`).
  The derivation bound stays the program's length, so a chain through specializations nested deeper than the program is cut off; no program of the fragment approaches it.
  `inheritance_erasure` assumes no class template declares a base (`Program.templatesBaseFree`): erasure is not extended to specializations, as the plan said.
- 2026-10-26 — Stage specialization-lookup landed.
  For the point of instantiation, a declaration refers to a specialization only with ground arguments (`Decl.mentionsSpecOf`): the current instantiation, and any dependent specialization, is referenced from a templated context, whose point is the enclosing specialization's, out of the fragment.
  The member call `obj.f(args)` now leads with the object (`Program.memberCallOn`); the fragment's members being `const`, no earlier case moved.
  An object of specialization type is not declarable, `Decl.object` naming a class, so the call on one is observed as `is_invocable`.
- 2026-10-26 — Stage derivation-base landed.
  An instance may declare the type of its value (`Decl.instance`), which enters only where a member call on the value resolves: the lookup's value keeps its name `instance_of<a, i>` in deduction, so nothing about the lookup moved.
  A member-call requirement forms its types through the environment and reads the object's class through the lookup when `remove_cvref_t<decltype(TC)>` names one (`Program.lookupValueType`).
  The derivation base is the class template it is, and the operation object's constraint is the header's requires-expression, resolved; the abstract object's oracle (`memberAtomics`) stays as the specification the earlier theorems are about, agreeing with the computation exactly where the implementation's member is accurate.
- 2026-10-26 — Stage class-template-docs landed; the phase is closed.
  [temp.inst]/10 and [temp.spec.general]/4 stay in scope without a counterpart: the first says an instantiation that resolution does not need may not happen, which no theorem rests on, and the second defines a specialization.

---

## object-model

**Question:** Where does the object model live, and how does it relate to the type system the model already has?
**Status:** DECIDED 11 November 2026.
**Decision:** On the Standard side, in `Overload/Object/*.lean`, namespace `Overload.Object`, importing `Overload.Aggregate` and `Overload.Traits` for what a class is: its elements, bases then members ([dcl.init.aggr]/2), whether its special members are trivial, user-provided or deleted, whether it is an aggregate, an implicit-lifetime class, trivially copyable or standard-layout.
The object model adds layout, bytes, objects, pointers and the operations, as an abstract machine over traces (`Op`, `Machine.step`, `Machine.run`) with a four-valued outcome (`Behavior`: defined, erroneous, undefined, ill-formed).
Nothing on the typeclass side imports it yet, and it imports nothing of the typeclass side.
**Why:** The two questions that want an object model, why `std::launder` and `std::start_lifetime_as` exist and what the initialization profile does and does not prevent, are about the language, not the encoding, so they belong on the Standard side.
The type system's judgements are the ones the lifetime rules consult: vacuous initialization needs triviality ([basic.life]/2), `start_lifetime_as` needs implicit-lifetime types ([obj.lifetime]/3), the union assignment rule needs a trivial non-deleted default constructor ([class.union.general]/5).
A separate library would have to restate them.
A separate Lake library in the same repository was considered and rejected for the same reason: the dependency is real, and the layering lint already says what may import what.
**Decided by:** the author's request of 11 November 2026, the design by the session.
**Log:**

- 2026-11-11 — Decided; stage object-machine landed the same day.

---

## object-fragment

**Question:** What does the object model cover, and what does it leave out?
**Status:** DECIDED 11 November 2026.
**Decision:** In: static, automatic and dynamic storage duration; scalar objects of the integer types; class objects of the program's classes with their bases and members as subobjects; unions declared to the model by name; arrays of `unsigned char` as the byte buffers that provide storage; the lifetime states not started, alive and ended; default-, value-, scalar and aggregate initialization, with a user-provided default constructor's effect on the bytes given as data; placement `new`, `new`, `delete`, `malloc`, `free`, destructor and pseudo-destructor calls; reads and writes of scalars through pointers; `reinterpret_cast` and `static_cast` of pointers, `&`, member access; `std::launder`, `std::start_lifetime_as`, `std::start_lifetime`, `memcpy`, byte stores that create nothing; block entry and exit with implicit destruction.
Out: the periods of construction and destruction ([class.cdtor]) and so virtual calls during them; arrays other than byte buffers; pointers stored in objects, so no pointer has an object representation; `mutable`; `[[indeterminate]]` on parameters; thread storage duration and the destruction of static objects; `volatile`; bit-fields; alignment, every region being suitably aligned; references as objects; the expression language that produces the operations, so no rule about sequencing within an expression.
A union's special members are the implicit trivial ones.
**Why:** The fragment is the traces the lifetime rules of [basic.life] and [intro.object] are about, and the two questions of `object-model` need no more: every example of [ptr.launder], [basic.life]/10, [intro.object]/15 and [obj.lifetime] is a trace of these operations.
Unions are in because the active member is the clearest case of an object that exists without being within its lifetime, and because `std::optional`-style storage is where the initialization profile meets code that initializes nothing on purpose.
Construction periods are out because they need subobject initialization order and `this` inside a constructor, which is a stage of its own.
**Decided by:** the session, on the plan of 11 November 2026.
**Log:**

- 2026-11-11 — Decided.
- 2026-11-11 — Functions join the fragment: free functions with pointer parameters and bodies that are traces, called by `Op.call`, each in a block of its own with its own names.
  Still out: constructor bodies, by-value parameters, recursion beyond the fuel, and functions as objects.
- 2026-12-04 — Destructor bodies and the period of destruction join the fragment (phase 17, stage destruction-period).
- 2026-12-04 — Objects of pointer type join the fragment, with load, store, a null pointer value and assignment of a trivially copyable object ([pointer-members](#pointer-members)).
  Still out: pointer arithmetic and comparison, pointers to members and to functions, and copy and move constructors with bodies.
- 2026-12-04 — References join the fragment as bindings ([reference-representation](#reference-representation)): declared at block scope or as members of an aggregate, bound directly.
  Still out: reference parameters and results, references of static storage duration, and binding to a base subobject or through a conversion.
- 2026-12-04 — Temporary objects join the fragment, with the full-expression as an operation, reference parameters and results of functions, and mem-initializers for reference members.
  Still out: a prvalue of a class with a constructor body, arrays, by-value parameters and results, and what leaves a full-expression by an exception.
- 2026-12-04 — A correction, found by stage lending-warrant.
  A call, a constructor body and a destructor body each restored the caller's pointer variables as they were before the body ran, so a pointer into storage the body released came back valid and a read through it was reported as outside the object's lifetime.
  `Machine.afterBody` now invalidates such a pointer on return ([basic.stc.general]/4).
  The behaviour was undefined before and after; the reason changed, and `Pointers.owner_deletes` was restated to the right one.
  No other theorem moved.

---

## object-representation

**Question:** What is the layout of a class, and what are the bytes of an integer?
**Status:** DECIDED 11 November 2026.
**Decision:** Layout is sequential with no padding: a class's elements, bases then members, at increasing offsets, each the size of its type; a union's members all at offset zero; an empty class one byte ([intro.object]/8).
An integer's size is the least of 1, 2, 4 and 8 bytes whose range covers it, from the widths of `integer-widths`, and its object representation is little-endian two's complement (`Overload.Object.encode`, tagged `@[assumed "object-representation"]`).
`bool` is one byte whose only valid value representations are 0 and 1, so any other byte is undefined to read ([conv.lval]/3).
**Why:** The Standard leaves the value representation of integers and the layout of classes to the implementation, and the theorems do not depend on either: a theorem about `start_lifetime_as` says the created object's representation is the storage's contents, whatever they encode.
One concrete choice lets the machine compute and the examples state values.
It is the layout the differential compilers use on the fragment's classes, which have no padding to speak of, so an emitted case that reads bytes agrees with them.
**Decided by:** the session, on the plan of 11 November 2026.
**Log:**

- 2026-11-11 — Decided.

---

## implicit-creation

**Question:** How does a deterministic machine model [intro.object]/13, which creates "zero or more objects of implicit-lifetime types in its specified region of storage if doing so would result in the program having defined behavior"?
**Status:** DECIDED 11 November 2026.
**Decision:** Lazily.
An operation that implicitly creates objects records the range of storage and its epoch, the number of objects that existed and the clock reading when it ran (`ImplicitRange`).
When a glvalue of an implicit-lifetime type is formed at an address in the range and no object of that type is within its lifetime there, the object is created then, provided no object created since the operation overlaps it and every object from before the operation that overlaps it is either a byte array that provides storage for it or one not used since the operation, whose lifetime the creation ends (`Machine.implicitlyCreatable`, `pointAt`).
The implicit-lifetime subobjects of the created object are created with it, others not within their lifetime.
Nothing is created for a type that is not implicit-lifetime, and `std::launder` creates nothing.
**Why:** The Standard's rule is a choice over whole-program behaviour, which a step function cannot make.
The lazy construction creates only objects the operation could have created: at the operation the range held no object created since, and an object from before that is not used again could have had its lifetime ended by the reuse.
If the program does use such an object later, the model has ended its lifetime and the use is undefined, which is also what the Standard says, since no set of objects would have given both uses defined behaviour.
The construction is sound and not complete: a program defined under some set the rule never constructs is undefined under the model.
The byte buffer example in `Overload/Object/Launder.lean` shows the shape: a `Pair` read first is created by the buffer's creation; bytes stored afterwards create nothing, so a read as `int` finds no object until `std::start_lifetime_as`, while `memcpy` records its own range and the read after it is defined.
**Decided by:** the session, on the plan of 11 November 2026.
**Log:**

- 2026-11-11 — Decided.
  The use clock was added when the `memcpy` case failed: without it an object created and read before the `memcpy` blocked the creation the `memcpy` permits.

---

## initialization-profile

**Question:** How is P4222R3, "An initialization profile", stated against the object model, and what do the theorems about it say?
**Status:** DECIDED 11 November 2026.
First stated the same day from a reconstruction; restated against the paper (P4222R3, Stroustrup, 22 October 2026) once the author supplied it.
**Decision:** Two modules.
`Overload/Object/Profile.lean` keeps the paper's definition rule alone, every variable initialized at its definition or marked, with `[[indeterminate]]` as the fragment's mark, and shows the rule's subject is variables where the hazard's is objects.
`Overload/Object/P4222.lean` transcribes the paper's rule set as a checker over traces (`check`, `accepts`): a definition is initialized by an initializer, a user-provided default constructor, default member initializers throughout, or static storage (§2, §3, §4.1); an uninitialized definition must be marked `[[uninit]]` and an initialized one must not (§4.1, §5.4); `construct_at` sets the mark and is an error on initialized memory, `destroy_at` clears it and is an error on uninitialized memory (§4.6, §8.2); a read of uninitialized memory is an error except through `unsigned char` or `std::byte` (§4.1, §4.6); assignment initializes a complete scalar (§1.3) and a member marked `[[uninit]]` of an initialized class (§5.2), and is an error on a member of an uninitialized aggregate or union (§5.4, §5.6); bytes stored through byte lvalues are allowed and leave the mark (§4.8); `memcpy` sets it; casts and `std::launder` carry the mark (§6); `now_init` sets it (§4.4); a constructor must initialize every member not marked `[[uninit]]` (§5.1, `classViolations`).
Four readings the paper leaves open are fixed: the analysis knows every alias, each pointer carrying the root and member path it was derived from; `malloc` is `[[ref_to_uninit]]` (§4.3); `std::start_lifetime_as`, which the paper does not mention, is checked under both the unannotated reading, a function returning a pointer to initialized memory, and the `[[ref_to_uninit]]` reading (`Annotations.startLifetimeAsRefToUninit`); the hazard is undefined or erroneous behaviour of the run.
Functions, `[[ref_to_uninit]]` on parameters and `[[must_init]]` are outside the fragment.
**Why:** The paper states its guarantee as "no use of uninitialized objects" (§8.2) and asks that the guarantee, not the rule list, be what is specified (§7).
The object model is where that guarantee can be checked, and the checker is the rule list.
The result is the table at the end of `P4222.lean`: six accepted traces with undefined behaviour, where the profile's mark says initialized and the Standard has a dead object (the [ptr.launder]/6 example with the destructor call the profile requires, a base subobject recreated as a complete object), a union member never active, or no object at all (a cast, a reused byte buffer, `start_lifetime_as` over `malloc`); and four rejected traces with none, where the mark says uninitialized and the Standard has a live object with a determinate value (member assignment into an `[[uninit]]` aggregate and union, `construct_at` over a live object, `start_lifetime_as` under the annotated reading).
The profile's "initialized memory" is a third state beside lifetime and value state, and it is the one of the three the Standard does not have.
The most favourable alias reading is chosen so that no finding rests on what the analysis fails to see.
**Decided by:** the session, on the author's request of 11 November 2026 and the paper the author supplied.
**Log:**

- 2026-11-11 — Decided provisionally from a reconstruction.
- 2026-11-11 — Restated against P4222R3.
  The paper's own examples of §4.1, §4.6, §5.4 and §5.6 reproduce (`loc_rejected` to `construct_twice_rejected`).
  The annotated `start_lifetime_as` reading first left the referent's mark alone, which accepted the defined case; a `[[ref_to_uninit]]` result marks the referent uninitialized.
- 2026-11-11 — P4416R0, the proposed wording, read.
  The checker gains `Rules`, with the design paper's reading as the default and `Rules.wording` for the five points where the wording differs: no byte-read exception, byte stores into an `[[uninit]]` array are uses, `memcpy` is not an initialization, unannotated functions' pointer arguments must refer to initialized objects, and an automatic object of a type that is not trivially destructible must be initialized at scope exit.
  `std::start_lifetime_as` gets the wording's reading as a third value of `Rules.startLifetimeAs`.
  A delete-expression is not a destruction in either paper, and the checker follows them.
  The wording's examples reproduce (`Overload/Object/P4416.lean`), one of them as ill-formed by the wording's own rules.
- 2026-11-11 — Functions.
  A function of the model is a trace with pointer parameters and an optional returned pointer (`FunDef`); its annotations are a `FunSig`, with the parameter attributes, `[[now_init]]`, a `[[ref_to_uninit]]` result and its own `[[uninit]]` names.
  A call affects the caller's marks only through the attributes (P4416R0 [profiles.init.analysis]/1 note), each body is checked alone with `[[must_init]]` obligations and the return rule ([profiles.init.ref]/5, /6), and an unannotated function is plain throughout ([profiles.init.general]/5).
  Constructor bodies are not functions of the model yet; they need the period of construction.
- 2026-12-04 — `P4222.checkOp` passes `Op.nullPtr`, `Op.loadPtr`, `Op.storePtr` and `Op.assign` by.
  The profile has no rule for them in the model: a pointer loaded from an object is not tracked as initialized or not, and no profile theorem runs a trace that has one.
- 2026-12-04 — `P4222.checkOp` passes the four reference operations by as well.

---

## construction-period

**Question:** How does the object model represent an object whose constructor is running, and what does a constructor with a body do?
**Status:** DECIDED 12 November 2026.
**Decision:** A class with a constructor body (`CtorDef`, held in `Model.ctors`) is created under construction: the object has `Life.constructing` and its elements `Life.notStarted` ([class.cdtor]/3).
`Machine.construct` then initializes the elements in declaration order whatever order the mem-initializer list is written in ([class.base.init]/15), each from its mem-initializer (`MemInit.value` with an `Init`, or `MemInit.fromMember`, a copy of another element's value, as `a(b)` does) or by default-initialization, the element's lifetime beginning when its initialization completes ([basic.life]/2); a `fromMember` read of an element that has not begun is a read outside its lifetime ([basic.life]/8).
The body is a trace run in a block of its own with `this` bound to the object, a pointer to a member of a constructing object may be formed, and the object's lifetime begins when the constructor returns ([class.base.init]/11).
A class without an entry keeps `ctorInits`.
A mem-initializer overrides a default member initializer ([class.base.init]/12).
Out: delegating and inherited constructors, virtual bases, constructors with parameters, exceptions thrown by a constructor, member subobjects of class type that have constructor bodies of their own, virtual calls during construction, and the period of destruction.
**Why:** The profile's rule for members, P4416R0 [profiles.init.class]/1, is stated of the start of the body, and the rule it relies on for the list, that members are initialized in declaration order, is where a mem-initializer reads an element that is not yet there.
Neither paper nor the wording has a rule for the order of the list, so the profile cannot see it.
The object model had to make the interval between "storage obtained" and "initialization complete" observable to state that.
One state for the whole object, constructing, with the per-element lifetimes carrying the rest, is the least that does it.
The checker's constructor rules (`P4222.ctorViolations`) are the wording's: a member the list and its default initializer leave uninitialized must be marked `[[uninit]]`, a marked member must not be named in the list, and a marked member stays uninitialized outside the constructors even when the body assigned it.
**Decided by:** the session, on the author's request of 12 November 2026 to start stage 4.
**Log:**

- 2026-11-12 — Decided; stage object-construction landed.
- 2026-12-04 — The period of destruction landed with phase 17's stage destruction-period: `DtorDef`, `Life.destructing`, `Machine.destructWithin`.
  A class with a body, or with a subobject whose class has one, is destroyed in two phases; any other as before.
  Still out: virtual destructors, exceptions thrown by a destructor, and destruction of static objects.

---

## owning-definition

**Question:** What does it mean for an object to own another, when the Standard has no term for it?
**Status:** DECIDED 4 December 2026.
**Decision:** What an object owns is what its destructor destroys.
In the model, `State.reach s o`: the objects whose lifetime ends in the run of `o`'s destruction and would not have ended otherwise at that point; `owns s o x` is membership.
It is defined on objects.
A wrapper owns an alternative when the wrapper object owns the object that alternative holds, and a type owns in the sense that every object of it does.
A definition and theorems, never a rule, as `value-nature` is.
Shared owners, whose reach depends on a count, are out of phase 17's fragment; the definition needs a word for joint owning and does not have one.
**Why:** The author's account, in the model document: a `T` owns itself and its members, and perhaps what it owns is what its destructor destroys.
Members alone is too narrow, since `unique_ptr`, `indirect` and `vector` destroy objects that are not members.
The destructor's reach separates two classes with the same members and the same reads, which is why lending has to be declared and cannot be observed.
On objects, because the machine has objects and the per-alternative statement follows from it; the other way round does not.
A reference that extends a temporary's lifetime owns it under this definition and one bound to an lvalue does not, with the same declared type, which is the case the author wants called out.
**Decided by:** the author, 4 December 2026, on both points: the definition on objects, and shared owners out.
**Log:**

- 2026-12-04 — Raised as an open entry with the draft of [phase 17](plan.md#phase-17-owning-and-lending).
- 2026-12-04 — Decided, in an interview with the author, one entry at a time.
  Nothing is built.
- 2026-12-04 — The author, refining it: a type owns the things its destructor always destroys, which is a good as-if rule.
  Real code has conditional destruction, and for the cases that are not broken an object can be invented that does own, as for `shared_ptr`: the count is the owner and each `shared_ptr` a handle onto it.
  So shared owners have an account and are still out of the fragment.
  In the model `reach` is computed in one state; "always" is the statement over every state, which the concrete theorems do not make.
- 2026-12-04 — Stage destruction-period landed: `Machine.destroyedBy`, and `Lending.reach` and `Lending.owns` with five theorems on one trace.
- 2026-12-04 — Stage pointer-members landed: `Lending.Held`, seven theorems.
  `Handle` and `Owner` have the same members and differ in what they own, by the destructor body alone.
  A give leaves one owner and a copy two.
- 2026-12-04 — Stage references landed: `Lending.Referred`.
  A reference member is not in its holder's reach, and is not an object that could be.
  Owning is asked of objects, so it is not asked of a reference at all until a reference extends a temporary.
- 2026-12-04 — Stage temporaries landed: `Lending.Extended`.
  The definition is on objects and a reference is none, so "this reference owns" is stated by `endedBy`, the objects an operation ends, read off two runs.
  It is the same idea as `reach` and not the same function; if lending-warrant needs one notion for both, this is where they meet.
- 2026-12-04 — Stage lending-warrant landed.
  The first fact of the warrant is the definition turned round, as the model document said: the owner fails `outlivesOn` exactly where its destructor reaches the referent.
  It fails nowhere else: assigning over an `Owner` copies the pointer and deletes nothing, the leak a real `unique_ptr` does not have, because the model's assignment is the implicit one.
- 2026-12-06 — Phase 18, stage [loan-term](plan.md#loan-term-stage): `owns` orders the derived books.
  A holder whose destruction reaches its referent gives its name back after that destruction, so the `unique_ptr` shape claimed as lending destroys its referent under its own loan (`false_claim_books_a_loan`).
  Owning is what makes the false claim show in the books.
- 2026-12-06 — Phase 18, stage [shared-owners](plan.md#shared-owners-stage): shared owners are in the fragment, on the author's account, with the definition unchanged.
  The count owns the pointee; a `shared_ptr` owns the count and the pointee when it is the last and owns neither otherwise (`shared_owner_reach`, `count_owns`).
  So the word for joint owning is not needed: the count is one owner, and each `shared_ptr`'s `reach` depends on the state.
  Read as what a destructor always destroys, the type `shared_ptr` owns only itself and its member, and the count's type owns the pointee.

---

## lending-side

**Question:** Where do owning, lending, the handle and the warrant live, given that none is the Standard's?
**Status:** DECIDED 4 December 2026.
**Decision:** A third side, `Overload/Lending/*.lean`, namespace `Overload.Lending`.
It imports the Standard side and is imported by nothing on it; `#check_layering` gains the rule.
References, temporaries, pointer members and destruction are the Standard's and stay under `Overload/Object/`.
The typeclass side may import Lending.
**Why:** The warrant is a theory about library types, and it will grow: the proxy checker, the ledger.
`value-nature` was two definitions on the Standard side and needed no lint; this is a vocabulary, and the lint is what keeps a transcribed rule from coming to depend on a term that is the author's and not the draft's.
Not under `Typeclass`, because the encoding is one consumer of it and `optional<T&>` is not a typeclass question.
**Decided by:** the author, 4 December 2026.
**Log:**

- 2026-12-04 — Raised as an open entry with the draft of [phase 17](plan.md#phase-17-owning-and-lending).
- 2026-12-04 — Decided, in an interview with the author, one entry at a time.
  Nothing is built.
- 2026-12-04 — `Overload/Lending/Owning.lean` is the first module, landed with stage destruction-period.
  `layeringBreaches` refuses an import of `Overload.Lending` from the Standard side and of `Overload.Typeclass` from the lending side.
- 2026-12-04 — Stage lending-warrant landed: `Overload/Lending/Warrant.lean`, which imports `Overload.Models` for `Semantic` and `Claims` and nothing from the typeclass side.

---

## pointer-members

**Question:** How does an object hold a pointer, which `object-fragment` ruled out?
**Status:** DECIDED 4 December 2026.
**Decision:** A scalar leaf of pointer type whose value is one of the four pointer values ([basic.compound]/3), held beside the bytes and not encoded in them.
`memcpy` and the implicit copy carry it whole.
Read through `unsigned char` it is indeterminate.
That last is wrong by the Standard, where a pointer's bytes are a valid representation: a trace that inspects them is reported undefined when it is not.
It is a known limit, and no trace of phase 17 inspects them.
`object-representation` is unchanged, and pointer provenance in bytes stays out.
**Why:** A handle is a class with a pointer member, so without this there is no `optional<T&>` to model and no `unique_ptr` shape to set against it.
A real representation, an address in bytes with provenance beside them, is faithful and touches every `decide` proof the object model has, for a property no lending theorem reads.
Every clause of `Machine.step` that looks at bytes is to be checked against the opaque value when the stage lands.
**Decided by:** the author, 4 December 2026.
**Log:**

- 2026-12-04 — Raised as an open entry with the draft of [phase 17](plan.md#phase-17-owning-and-lending).
- 2026-12-04 — Decided, in an interview with the author, one entry at a time.
  Nothing is built.
- 2026-12-04 — Stage pointer-members landed.
  The value is in `Region.held`, keyed by offset, and the eight bytes under it are indeterminate.
  The clauses that look at bytes, checked against it: `writeBytes` drops any held value it overlaps, so every write and `storeBytes` destroys one; `copyRange` carries the values wholly inside the range, for `memcpy` and `Op.assign`; `release` invalidates values held into the released region, as it does named pointers ([basic.stc.general]/4); `readThrough` refuses a pointer as not scalar, so only `Op.loadPtr` reads one; zero bytes load as the null pointer value, which is how value-initialization gives one.
  Three things are the model's and not the Standard's.
  One byte written over a pointer leaves the rest indeterminate, so the load is undefined for that reason and not for an invalid representation.
  An object of pointer type created over a held value without initialization keeps the value, as an `int` keeps its bytes.
  A constructor's `fromMember` initializer reads through `readThrough` and so cannot copy a pointer member.

---

## reference-representation

**Question:** What is a literal reference in the object model?
**Status:** DECIDED 4 December 2026.
**Decision:** A binding: an entry in the state from a name, or from a holder and a member, to a pointer value, with a lifetime ([basic.life]/3, [basic.stc.general]/4) and no object ([dcl.ref]/4).
No operation takes its address, reads its size or rebinds it ([dcl.ref]/5, [dcl.init.ref]/2), and every use is a use of the referent ([expr.type]/1).
A class with a reference member has no layout entry for it, so the size of such a class is wrong in the model; no trace of phase 17 reads it.
The rebinding reference, a class with a pointer member, is the primitive the lending theorems are stated on.
The binding is what the language supplies.
**Why:** The language cannot speak of a reference apart from its referent, and in the model there is then nothing there to speak of: that a reference is no object is the shape of the state and not a theorem about it.
A const pointer object with sugar is how compilers implement one, and it would make the model say what the Standard does not, that a reference has an address and a size, with the special cases carved back out of an object that should not have been one.
**Decided by:** the author, 4 December 2026.
**Log:**

- 2026-12-04 — Raised as an open entry with the draft of [phase 17](plan.md#phase-17-owning-and-lending).
- 2026-12-04 — Decided, in an interview with the author, one entry at a time.
  Nothing is built.
- 2026-12-04 — Stage references landed.
  Two tables, `State.refs` and `State.memberRefs`, and a reference member filtered out of `Model.elements`.
  What the choice cost, as the decision expected: `sizeOf` of a class with a reference member is the size of its other members (`reference_member_has_no_layout`), and `memcpy` over one carries no binding.
  What it gave: `reference_is_no_object` is a count of objects and regions, and there is no operation to refuse for taking a reference's address.
  A named reference is found by name among those the running function declared; a call hides the caller's and restores them.
  Bound only directly so far, and only to an object of the reference's own type: no base subobject, no conversion.
  A reference member is bound by `Op.varRefs`, aggregate initialization, alone; a mem-initializer is owed to stage temporaries, which needs one for [class.base.init]/8.
- 2026-12-04 — Stage temporaries landed.
  An extended temporary joins the innermost block at the binding, so it is destroyed with the reference and in reverse order with the block's objects; the binding keeps no record of it.
  A reference parameter is a named reference of the callee's block, bound in the caller.
  A returned reference is bound before the callee's block ends and read after, so one to a local comes back referring to nothing.
- 2026-12-06 — Phase 18, stage [extension-paths](plan.md#extension-paths): `MemberRef` gained `temporary`, the temporary a reference member of a temporary aggregate was bound to.
  The binding still has no object, and the temporary is still an object of the full-expression; the field is what lets extension find it when the aggregate is extended.
  A temporary aggregate is created as `Op.varRefs` creates its aggregate, members bound first.

---

## reference-special-cases

**Question:** Which of the language's rules about references follow from no account of what a reference is, and how does the model keep them apart from the rest?
**Status:** DECIDED 4 December 2026.
**Decision:** Each is one cited constructor of an inductive type, so `#rests_on` names the ones a theorem used.
Modelled in phase 17: lifetime extension ([class.temporary]/6); its three exceptions, the reference parameter, the parenthesized aggregate and the new-initializer; the ill- formed bindings of [class.base.init]/8 and /13 and [stmt.return]/6; reference collapsing ([dcl.ref]/7); a named rvalue reference reading as an lvalue ([expr.prim.id.unqual]/12); a reference member reading as an lvalue whatever its holder ([expr.ref]/8); a reference member deleting assignment ([class.copy.assign]/7); a `const&` bound to a temporary made by conversion, so that it does not refer to its initializer ([dcl.init.ref]/5); implicit move, the one place a name gives ([expr.prim.id.unqual]/12, /15); and the forwarding reference, a `T&&` that is not an rvalue reference ([temp.deduct.call]/3 with [dcl.ref]/7), stated on the type side, where deduction already is.
The list is not known to be complete.
**Why:** The author, 4 December 2026: that a reference can be a member and its referent is not destroyed, and that it is hard to speak of the reference apart from the referent, come from references in general.
The language did not decide what they are, so they are several things, not entirely coherently.
Of lifetime extension: a pragmatic choice, and everything was worse without it, but not well founded, one more special case because references are magic.
Calling these out one at a time is the purpose.
A theorem that holds without lifetime extension, or needs it, should say so by what it rests on.
**Decided by:** the author, 4 December 2026, who added the last three to the proposed list.
**Log:**

- 2026-12-04 — Raised as an open entry with the draft of [phase 17](plan.md#phase-17-owning-and-lending).
- 2026-12-04 — Decided, in an interview with the author, one entry at a time.
  Nothing is built.
- 2026-12-04 — Stage references landed: `Object.Special`, fourteen constructors, each cited.
  The four of [class.temporary]/6 share the paragraph, since citations go no finer than a sentence and the exceptions are bullets.
  "`#rests_on` names the ones a theorem used" does not hold as written for a theorem about a run: every run rests on all of `Machine.step`.
  So the machine records them instead.
  `State.specials` is the list a run used, in order of first use, and a theorem states it (`named_rvalue_binds_lvalue`, `plain_reference_uses_no_special_case`).
  For the theorems that are not runs, those of `Object.Reference`, `#rests_on` does name the sentence.
  Recorded by runs so far: collapsing, the named rvalue, and a reference member read through an rvalue holder.
  A reference member deleting assignment is ill-formed before there is a state to record it in.
- 2026-12-04 — Stage temporaries landed.
  `Site` is the eight places a reference is bound and `Site.fate` what each does with a temporary: extend, leave to the full-expression, or refuse.
  The fate is a function of the site alone, which is the incoherence stated as a type: nothing about the reference or the temporary enters.
  A run records extension and each exception it used; an ill-formed binding carries its rule in the reason, `Why.bindsTemporary`.
  Three results to carry to the model document.
  The same declared type owns or does not by the value category of its initializer (`extended_reference_owns`, `lvalue_reference_does_not_own`).
  A temporary that passes through a function, `std::move` or one that returns its parameter, is extended by nothing (`moved_temporary_dangles`, `passed_through_dangles`).
  And the return statement refuses a temporary and accepts a local, which dangles the same (`returned_temporary`).
  Not modelled: the recursive extension of a temporary bound to a reference member of a temporary aggregate, and the contexts of [class.temporary]/7 to /10.
- 2026-12-06 — Phase 18, stage [extension-paths](plan.md#extension-paths) landed: three more constructors of `Special`, `forRangeInitializer` ([class.temporary]/7), `structuredBindingTemporaries` (/10) and `backingArray` ([dcl.init.list]/6).
  `Site` has eleven constructors: `forRange` and `structuredBinding`, which extend, and `temporaryAggregate`, which leaves a temporary with the temporary aggregate holding the reference (`Fate.withHolder`).
  The fate is still a function of the site alone (`Reference.fates`).
  The recursion through a reference member is not a constructor of `Special`: it is a note, and a run that uses it records lifetime extension once.
  Of what the last entry left out, only the expansion statements of [class.temporary]/8 and /9 remain.
- 2026-12-28 — A sweep of the draft for rules about references not in `Special` turned up forty-one candidates; the author ruled on the twenty-two that were unclear, by interview, one at a time.
  The sweep and each ruling are in the reference-semantics workspace, `catalogue/literal-reference-sweep.md`.
  Seven constructors are added, each cited: `expansionStatementTemporaries` ([class.temporary]/8 and /9), `undefinedBinding` ([dcl.ref]/6), `referenceTypeMeasuresReferent` ([expr.sizeof]/2, [expr.alignof]/3, [expr.typeid]/6, against [class.mem.general]/7), `capturedReferenceNamesReferent` ([expr.prim.lambda.capture]/13), `referenceMemberNotStandardLayout` ([class.prop]/2), `referenceMemberDeletesDefaultConstructor` ([class.default.ctor]/2, [dcl.init.aggr]/6) and `referenceMemberTriviallyCopyable` ([class.prop]/1 and [basic.types.trivial]/4, against [dcl.init.ref]/2).
  The author's mark for most of them: the language holds two accounts of a reference at once, the pointer and the binding.
  `convertedTemporary` is widened to rvalue references and to a reference to const bound to a bit-field ([class.bit]/3), and `forwardingReference` to partial ordering ([temp.deduct.partial]/9); neither is a new case.
  Nine candidates follow from the account and four are not about references; the list is still not known to be complete: coroutine reference parameters and the conditional operator were not swept.
  No run records the new constructors yet: `null_reference` and `binds_outside_lifetime` cite [dcl.ref]/6 directly, and the others have no operation in the machine.
  The probes of the sweep found that GCC 16 does not extend the temporaries of an enumerating expansion statement, and that Clang 23 crashes on the same case.
- 2026-12-29 — The differential has a case for each new constructor but `expansionStatementTemporaries`, and for both widenings: fourteen cases in `Overload/Object/ReferenceEmit.lean` (`specialCases`), nine expected well-formed and five ill-formed.
  The model lists these rules and does not compute them, so each expectation is stated by hand, with a contrast against a pointer where the language parts the two.
  GCC 16.2.1 and Clang 23.1.7 agree with all fourteen, at `-std=c++23`; the whole run of 685 programs has no disagreement not already listed.
  Two cases test less than their rule: constant evaluation refuses the null case at the indirection, before the binding of [dcl.ref]/6, and the rebinding by `memcpy` cannot run in constant evaluation, so that case asserts only the traits.
  The expansion statements are C++26 and the harness compiles with `-std=c++23`.
  CI's compilers, GCC 15 and Clang 21, found one: Clang 17 to 21 accept the null case, which is filed in `docs/findings.md` and listed as known.

---

## lending-proxy

**Question:** Which static rule is compared with which hazard, to say how far a type-level refusal is from preventing a dangling read?
**Status:** DECIDED 4 December 2026.
**Decision:** Two rule sets of one checker over traces.
The refusal test: `reference_constructs_from_temporary` on the source alternative's template argument qualified as the wrapper is, which is what the deleted overloads of `optional<T&>` and `expected<T&, E>` implement.
The lending declaration: `enable_borrowed_range` and P4270's `enable_borrowed_nullable`, which a consumer checks before letting a reference out of an rvalue.
The hazard is a run in which a read through a handle or a binding is an access outside the referent's lifetime.
Each rule set is compared with the hazard alone, in both directions on concrete traces, and then the two together.
**Why:** They are written by different people for different purposes: the refusal test by the author of a wrapper, about construction; the declaration by the author of a type, for its consumers.
Separately, the comparison shows which hazards each catches.
Together, it shows whether the pair catches anything neither does alone, which is what would say whether a value result that is itself a handle is within reach of the declaration.
The shape is `initialization-profile`'s, with P4222R3 and P4416R0 as two rule sets.
**Decided by:** the author, 4 December 2026.
**Log:**

- 2026-12-04 — Raised as an open entry with the draft of [phase 17](plan.md#phase-17-owning-and-lending).
- 2026-12-04 — Decided, in an interview with the author, one entry at a time.
  Nothing is built.
- 2026-12-04 — Built, as [stage lending-proxy](plan.md#lending-proxy-stage).
  The checker is over lends and not bare traces: a rule on types has to be told the target, the source wrapper, its template argument and how it is held, and a trace does not carry them.
  A handle in the traces is a pointer name of the run.
  The hazard counts a read of a union member that is not active, which is how a change of alternative shows.
  The answer to the question about the pair: together the rules refuse what either refuses and no more, by definition of asking both, and the value result that is itself a handle is out of reach of both.
  The declaration is true of it.
  What goes wrong there is that the referent is gone, which the warrant never covered.
- 2026-12-04 — Two results that were not planned.
  The rvalue owner that dangles and the loan to a parameter that does not are the same lend to any rule on these types, so no such rule is right about both.
  And the trait reads the declared type of a conversion function, so a class that converts to a reference into itself and a handle that converts to its referent are one case to it.
- 2026-12-04 — Owed.
  Emitted cases for the trait: Clang 18 has no `__reference_constructs_from_temporary`, so a case would fail there for want of the builtin and not as a finding, and the default compilers of `make differential` include it.
  The trait between two different scalar types is left to the oracle, as `is_convertible` is.
  A trace with a class that converts, where the machine would run the conversion: the lend that converts spells the conversion as the temporary it makes.
- 2026-12-06 — Phase 18, stage [scalar-trait](plan.md#scalar-trait): the trait between two different scalar types is no longer left to the oracle.
  `Program.referenceConstructsFromTemporary` asks `standardConversion`, so `const long&` from `int` is true and from `long&` false (`scalar_conversion_binds_temporary`).
  `trait_matches_machine` compares the trait with the machine on 81 pairings of `int`, `long` and `bool` as `const D&`, `D&` and `D&&` against a prvalue, an lvalue and an xvalue: the trait is true exactly when the machine's binding extends a temporary.
  The machine does not ask the trait: it binds the initializer as written and, when that is ill-formed, the converted initializer, the order of the bullets of [dcl.init.ref]/5.
  The refusal test's verdicts in `Proxy` are unchanged, since none of its lends is between two scalar types.
- 2026-12-06 — Phase 18, stage [loan-term](plan.md#loan-term-stage): the lends are booked by the machine (`derived_proxy_books`).
  The four accepted hazards do not balance and the two refused lends free of the hazard do, as booked by hand.
  The value result that is itself a handle fails for another reason than by hand, a read by a name that holds nothing, since the books do not see inside the call that destroys the referent.
- 2026-12-06 — Phase 18, stage [lending-differential](plan.md#lending-differential): the trait's cases owed on 2026-12-04 are emitted.
  Each is `static_assert(__reference_constructs_from_temporary(T, U) == b)` with `b` what `Program.referenceConstructsFromTemporary` computes over `Program.temporaryProgram`, in `Overload/Object/ReferenceEmit.lean`.
  There are 218: `const D&`, `D&` and `D&&` against `S`, `S&` and `S&&` for `D` and `S` among `int`, `long`, `bool` and `double`, two pointers to `bool`, and the converting constructor and the two conversion functions of phase 17 from each category.
  GCC 15 and 16 and Clang 21 and 23 agree with the model on all 218.
  Clang 18 still lacks the builtin, and a run with it fails every trait case for that reason; the cases are not listed as known for it, since that is no finding, and the compilers phase 18 names, the CI pins among them, all have it.

---

## loan-ledger

**Question:** What standing does the token ledger have in the model, and may a mutable loan be copied?
**Status:** DECIDED 4 December 2026.
**Decision:** The ledger is built, and quarantined: a second checker over traces, after Lisa Lippincott, *Balancing the Books*, C++Now 2025, with tokens for value, lifetime and storage held as a right or an immunity.
Nothing outside its stage rests on it.
It states the term of a loan, an immunity being out, and does not balance for a change of alternative under one.
A mutable loan is shared and not exclusive, and the model says so outright.
The warrant stands as written: a copy of a handle is as good as the original, mutable or not.
That the ledger does not balance for two copies of a mutable handle both writing is a finding about the ledger against C++ lenders, and not a defect of either.
**Why:** The ledger is the only candidate for stating the term of a loan, and a checker that is wrong is still informative when set against the machine.
It was read from slides only, and the correspondence has not been checked with its author, which is the reason for the quarantine.
On the mutable loan: the warrant already says it does not warrant exclusivity, `optional<T&>` is copyable, and so shared is what the text means today.
Saying it costs nothing and turns the ledger's disagreement into a result.
**Decided by:** the author, 4 December 2026, on both points.
**Log:**

- 2026-12-04 — Raised as an open entry with the draft of [phase 17](plan.md#phase-17-owning-and-lending).
- 2026-12-04 — Decided, in an interview with the author, one entry at a time.
  Nothing is built.
- 2026-12-04 — Built, as [stage loan-ledger](plan.md#loan-ledger-stage), in `Overload/Lending/Ledger.lean`.
  The books are not computed from a run.
  A booked trace is entries written beside the operations that realize them, because that a pointer is a loan, and when it is given back, is in no operation of the machine.
  So the ledger is told the term of each loan by whoever writes the entries, and its verdict is only as good as that booking.
  The three tokens move together except for a mutable loan, which transfers the value right alone.
- 2026-12-04 — Results.
  Read-only loans balance.
  The four lends that the refusal test and the declaration both accept do not, and the loan to a parameter that both refuse does.
  A copied mutable loan does not balance and its run is defined, as decided above.
- 2026-12-04 — A consequence of the reading, for the author to check against the talk: an immunity goes back only to its issuer, a copy of a handle is taken here to be issued by the handle copied, and so the original cannot be given back before its copy (`ledger_orders_the_returns`).
  The warrant's second fact says a copy is as good as the original, and dropping the original first is defined.
  If a copy is instead a second immunity from the owner, the order is free and the theorem goes; nothing else depends on the choice.
- 2026-12-04 — The author, thinking aloud on that question.
  Not a ruling; the status and the theorems stand.
  The author's points.
  Copy is the strange operation.
  The value 5 is never created or destroyed: an `int` that has the value 5 is in a sense a reference to a member of the class of ints, spelled in the machine as `0x5`.
  Destruction matters when a resource is involved, memory most often, and an object with no resource is what "trivial" names.
  Asked how many 5s there are, the reasonable answers are one or uncountably many, and one may be the more tractable.
  The model sits between objects of classes that always exist and the abstract machine of C++, which models a physical one.
  The model is lowered to code, the lowering is not an isomorphism, and code may be incorrect: in correct code a destructor models what the type owns, and reading ownership back from a destructor assumes the code is correct.
- 2026-12-04 — What was drawn from that in the session, by the assistant, and not confirmed by the author.
  With one 5, an object is a place that denotes a value; values are immortal and places are not.
  A handle is then a value type whose values are places, and a dangling handle is a value that outlived the place it denotes.
  On the ledger: an immunity reads as a fact, that a place keeps denoting its value, and a fact has any number of holders, in no order; a right reads as a capability to change what a place denotes, which is a resource and cannot be duplicated.
  That is a third reading of the copy, beside the two above: one immunity for the loan, any number of handles that name it, and the term ends when the last goes.
  Under it a copied read-only handle is no entry in the books and `ledger_orders_the_returns` is an artefact of counting names, while `ledger_rejects_copied_mutable_loan` stays a disagreement, since C++ duplicates a capability there.
  The term still has no home: the fact holds for an interval and nothing in the value says which.
  If the author takes this reading, `Entry.copy` posts nothing for an immunity and the one theorem goes.
  The fuller account is in the model document, [Values and places](https://github.com/steve-downey/expected/blob/main/docs/own-lend-give.md#values-and-places).
- 2026-12-04 — The author took a third reading and dropped the theorem.
  An immunity is a fact about the object, one per loan.
  A copy of the handle is a second name for that one fact, not a second immunity, so there is no issuer to return to and no order among the names.
  The loan is out until the last name is given back (`copied_immunity_is_one_loan`, `loan_is_out_until_the_last_name`).
  A right is a capability with one holder and is still not copied.
  `Imbalance.returnedWhileIssued` is gone.
  Decided by the author.
- 2026-12-06 — Phase 18, stage [loan-term](plan.md#loan-term-stage): the books are computed from a run, in `Overload/Lending/LoanTerm.lean`, and the hand-booked traces here are the check on them (see [loan-term](#loan-term)).
  The quarantine extends to that module: it imports the ledger, and nothing imports it.
  The trace of `copied_immunity_is_one_loan` became the definition `copiedImmunity`, so that it can be checked with the others.
  Derived, a copied model handle still does not balance, for a duplicated right, and a moved one does: a move hands the right on (`handle_term_ends_with_last_name`).

---

## loan-term

**Question:** What is a loan in a state of the machine, so that its term can be read off a run instead of written by hand?
**Status:** DECIDED 6 December 2026.
**Decision:** A loan is a pair of a holder and a referent.
The holder is an object of a type claimed to lend, `Lending.warrant`, whose pointer member points into the referent, or a binding that refers to it.
Holders with the same pointer value are names of one loan, the third reading of [loan-ledger](#loan-ledger) as a definition.
A loan is read-only when the pointee type is `const`.
A name's hold ends when it is destroyed, when its pointer is overwritten, or when it is moved from: a move hands the name to the destination, and the source stops being a name even though it still holds the pointer.
`Ledger.derive` steps the machine and posts the entries each operation realizes, and the existing ledger audits them unchanged.
The term is the interval in which the loan is in the state, and is a theorem for the model's handle and for a binding, not an entry.
**Why:** Phase 17 showed that no rule on types sees the term (`Proxy.same_types_different_term`), and its ledger was told the term by hand, so its verdicts were as good as the booking.
Reading the loan off the state removes the hand from everything but the claim, which is the one fact the type cannot show.
The hand-booked traces stay as the check on `derive`.
Books are derived only for claimed types, so a false claim books a loan that is not one, and that is where the fault lies, as the warrant has it.
On the move: a moved-from lender is in a valid but unspecified state ([lib.types.movedfrom]/1), and a consumer may not rely on it still naming the loan, so the books do not count it.
**Decided by:** the author, 6 December 2026, on both points.
The end on move is the author's, over the proposal that only destruction or overwrite ends a name.
**Log:**

- 2026-12-05 — Raised with the draft of [phase 18](plan.md#phase-18-the-term-of-a-loan).
- 2026-12-06 — Decided, in an interview with the author, one entry at a time.
  Nothing is built.
- 2026-12-06 — A consequence for stage loan-term: the machine does not tell a move from a copy for a trivially copyable handle, since both are `Op.assign`.
  `derive` needs the source's value category, from the trace or an annotation on the operation, to end a name on a move.
- 2026-12-06 — Built, as [stage loan-term](plan.md#loan-term-stage), in `Overload/Lending/LoanTerm.lean`, which imports the ledger and is imported by nothing but the root of the lending side.
  `Ledger.Loan.of` reads the loans off a state, and `Ledger.derive` posts what each operation realizes; the ledger audits them unchanged.
  A name is an object of a claimed type through its pointer member, a reference declared at block scope, a reference member, or a pointer name of the trace that stands for a handle.
  The last is not in the decision: the hand-booked traces keep their handles in pointer names, as `Proxy` does, and the machine gives a pointer name a pointee type and no declared type.
  So a trace says which of its pointer names are handles and what they refer to (`Handles`), the declaration `optional<const int&> h` that the trace's spelling lost; for a lend of `Proxy` it is the lend's target.
  Nothing else about a loan is told.
- 2026-12-06 — How a move is told from a copy.
  A booked run is a list of `Act`, an operation and a flag that its source is an xvalue, and the machine runs the operation alone, so `Op.assign` and the Standard side are unchanged.
  A move gives back the source's name and leaves the source idle, holding the pointer and naming nothing, until its pointer changes.
  `Loan.of` takes the idle holders, since a state alone cannot show them (`handle_term_ends_with_last_name`).
- 2026-12-06 — Where the run does not decide, `derive` follows rules stated in the module.
  A pointer name has no lifetime in the machine, so its hold ends after its last use in the trace, the earliest point the handle it stands for could be destroyed without changing the run.
  A hold is not ended by its pointer becoming invalid: a pointer into released storage still names the loan it was, which is how a destruction under a loan is seen at all.
  Within one operation, names that end are given back before the objects it destroys, except a holder whose destruction reaches its referent, which gives it back after; `Lending.owns` decides which.
  The run's outermost block is ended after the trace, so that what the trace leaves alive is destroyed.
- 2026-12-06 — The provenance of a read or a write, ruled for this stage.
  It is booked to the name the pointer was loaded from: the handle it is, the holder whose pointer member it was loaded from, the reference it was taken from, or, for a call's result, the first argument that holds the pointer value the call returns.
  A write through a pointer loaded from no name is the owner's, a `change` of the complete object written.
  The first argument wins when two hold the value; no trace of the phase has two.
- 2026-12-06 — Results.
  On the twelve hand-booked traces of the ledger the derived books balance exactly when the hand-written ones do (`derived_books_agree`), and the reason agrees on eleven.
  The twelfth is the value result that is itself a handle: booked by hand as destroyed under a loan, derived as a read by a name that holds nothing (`derived_reasons`).
  `derive` steps the operations of the trace and does not see inside a call, and the callee's pointer comes back already invalid, so the handle never names a loan.
  The four lends both rules accept that reach the hazard do not balance, and the loan to a parameter and the lent unit do (`derived_proxy_books`).
  A loan through two copies of the handle is out until the last is destroyed or overwritten, and a move ends it with the destination while the source is alive and holds the pointer (`handle_term_ends_with_last_name`).
  A binding's loan is out while the binding is, and an extended temporary is given back and then destroyed at the end of its reference's block (`binding_term_is_reference_lifetime`, `extended_temporary_term`).
  The `unique_ptr` shape claimed as lending destroys its referent under its own loan, and unclaimed it books no loan and balances (`false_claim_books_a_loan`).
- 2026-12-06 — A finding.
  A reference read from a handle is booked to the handle, so a read through it after the handle is destroyed is refused as a read by a name that holds nothing, though the run is defined and the warrant's first fact is that it is (`loaded_read_outlives_its_name`).
  Counting the reference as a name of its own would make it a copy, which for a mutable loan duplicates a right.
  So the ledger's reading and the warrant disagree about what a reference read from a lender is: to the warrant another name of the loan, to the ledger an action of the name it came from.
- 2026-12-06 — Phase 18, stage [shared-owners](plan.md#shared-owners-stage).
  `derive` learns `Op.addTo` as a write and sees through `Op.ifZero` to the operation it guards.
  The rule that a holder whose destruction reaches its referent gives its name back after that destruction asks `owns` in the state before the operation.
  For two copies of a `shared_ptr` ended by one operation, neither is the last in that state, so both give back first and the books balance; ended one at a time, the last gives back after and they do not (`shared_copy_is_a_loan`).
  The rule is right for a single holder and does not see that a shared owner's reach changes within the operation.

---

## lifetime-extension-reach

**Question:** Which paths and contexts of lifetime extension come into the model without an expression language, and how is a backing array modelled without arrays of class type?
**Status:** DECIDED 6 December 2026.
**Decision:** Of the paths in [class.temporary]/6, the subobject already modelled (`RefInit.sub`), a direct base, and a cast that does not use a user-defined conversion; recursion through a reference member of a temporary aggregate, per the note to that paragraph.
Not subscripting, `.*`, the conditional or the comma.
Of the contexts, the range-based `for` ([class.temporary]/7) and the structured binding (/10), as two `Reference.Site`s.
The backing array of an `initializer_list` ([dcl.init.list]/5, /6) is a temporary of a model class with one member per element, and the `initializer_list` a handle onto it holding a pointer and a length.
**Why:** Each path the model takes can be written with the operations and initializers it has; the four left out need expressions it does not have, and their omission is recorded rather than approximated.
The backing array is the case the model document cares most about, since an `initializer_list` is a standard lender.
A class with one member per element is the nearest shape without arrays of class type, and the differential cases will say whether a compiler agrees.
**Decided by:** the author, 6 December 2026, on both points.
**Log:**

- 2026-12-05 — Raised with the draft of [phase 18](plan.md#phase-18-the-term-of-a-loan).
- 2026-12-06 — Decided, in an interview with the author, one entry at a time.
  Nothing is built.
- 2026-12-06 — Stage [extension-paths](plan.md#extension-paths) landed, in `Overload/Object/Temporaries.lean` with the machinery in `Machine.lean`.
  The two paths are `RefInit.base`, the leading element `i` of a class glvalue, and `RefInit.cast`, a `static_cast` to a reference type that binds its operand directly, so that a cast to a base is a base and then a cast.
  The recursion needed a site the plan did not name: a temporary aggregate's member is bound at `Site.temporaryAggregate`, whose fate, `Fate.withHolder`, leaves the member's temporary with the aggregate, and `MemberRef.temporary` records which temporary that is.
  Extension is `extendTemporary`, which moves the temporary and every temporary its members hold, recursively, into the block; so a temporary aggregate that is not extended takes its member's temporary with it at the end of the full-expression (`reference_member_extends_recursively`).
  `RefInit.aggregate` has one reference member: a list of initializers would make `RefInit` a nested inductive, and the induction in `glvalue_agrees` would no longer be an ordinary one.
  The backing array is `Op.initList`, and the handle's pointer points to the array and not to its first element, since the model has no pointer arithmetic and reaches element `i` as member `i`.
  The returned case is `Op.returnList`, a return statement that initializes a result object through a pointer: the Standard does not say in so many words that the array is not extended there, and the model reads [stmt.return]/5, under which it is a temporary of the return statement's full-expression and ends with it.
  `Op.forRange` extends every temporary of its full-expression, bound to the range reference or not, which is what /7 says.
  `Op.structuredBinding` is the ref-qualified form over a class with no bases; the tuple-like case, whose `get` calls are what /10 was written for, needs calls returning class objects, and is not modelled.
  What /10 then says in the model is that the declaration ends its own full-expression (`structured_binding_temporaries_end`).
  Three rules joined `Special`: `forRangeInitializer`, `structuredBindingTemporaries` and `backingArray`.
  Beside the plan's five theorems, `base_of_temporary_extends_whole`.
- 2026-12-06 — Phase 18, stage [lending-differential](plan.md#lending-differential): the paths and contexts are emitted with constant evaluation as the oracle, in `Overload/Object/ReferenceEmit.lean`.
  The backing array as a class with one member per element is not what a compiler sees, so the case spells it with `std::initializer_list<int>` and reads element 1 through `begin()`: GCC 15 and 16 and Clang 21 and 23 agree that it is extended for a variable and dangles when returned from a function.
  The recursion through a reference member, the cast, the base, the range-based `for` and the structured binding agree on all four, and so does each hazard: a read after the extended temporary's block ends, or through a reference the path does not extend, is rejected.
  The range-based `for` is spelled over `P` given `begin` and `end`, since `pass(1)` is not a range, and needs C++23's P2718R0, which GCC 15 and Clang 19 implement.
  The disagreements are in the rules beside extension: GCC accepts a reference member bound to a temporary in a mem-initializer and in a default member initializer, which [class.base.init]/8 and /13 make ill-formed (`findings.md`).

---

## shared-owners

**Question:** What is a shared owner under the definition of owning as the destructor's reach?
**Status:** DECIDED 6 December 2026, built 6 December 2026.
**Decision:** The author's account in the log of [owning-definition](#owning-definition), built.
`Shared.count` is a model class with a counter and a pointer to the pointee, and its destructor deletes the pointee.
A `shared_ptr` is a handle onto the count: its copy increments the counter, and its destructor decrements it and destroys the count at zero, per [util.smartptr.shared.dest]/1 and /2.
The count owns the pointee; each `shared_ptr` lends from the count; the last to go ends the count.
The count is booked as its own owner, so its updates are the owner's and not writes through a loan.
`shared_ptr` is not claimed to lend up front: the phase checks the three facts on it and reports, and books its runs both with the claim and without.
Out: `weak_ptr`, aliasing constructors, custom deleters, and the atomicity of the count.
**Why:** It keeps the definition of owning unchanged, which phase 17 decided was said of objects, and it answers the question phase 17 left: of several shared owners, `reach` holds of the last to go, and that is the count's end.
It also puts a shared owner's term in the same terms as a loan's.
Whether a `shared_ptr` lends is a result to find and not a premise: a reference read through one outlives a copy and not the last copy, so the first fact as stated may fail.
**Decided by:** the author, 6 December 2026, on both points.
**Log:**

- 2026-12-05 — Raised with the draft of [phase 18](plan.md#phase-18-the-term-of-a-loan).
- 2026-12-06 — Decided, in an interview with the author, one entry at a time.
  Nothing is built.
- 2026-12-06 — A consequence: [loan-term](#loan-term) derives books only for claimed types, so without the claim a `shared_ptr` copy is booked as nothing.
  The stage runs both bookings and compares them.
- 2026-12-06 — Built, as [stage shared-owners](plan.md#shared-owners-stage), in `Overload/Lending/Shared.lean`, with the booked runs in `Overload/Lending/LoanTerm.lean`.
  The machine had no conditional and no arithmetic, and a destructor body is the same trace on every run, so it could not delete the count at zero alone.
  Two operations came in on the Standard side: `Op.addTo`, `*p += k;` ([expr.assign]/6), and `Op.ifZero`, `if (v == 0) op` ([stmt.if]/1), which guards one operation.
  `exec` runs the guarded operation as a trace would, so that a guarded `delete` runs the count's destructor body.
  Neither has a relation form, and the profile checker of `P4222` passes both by.
  The release is `if (--k->n == 0) delete k;`, read off the counter in the state, and no trace is written knowing which copy is the last.
- 2026-12-06 — The shapes.
  `Count` holds a counter, a pointer to the pointee and `Count* self`, a pointer to itself; `SharedPtr` holds a `const Count*`.
  The copy is the model function `share` on a value-initialized `SharedPtr`, since the model's constructors take no arguments and `Op.assign` is the implicit copy; the copy assignment and the move are model functions too.
  An empty `shared_ptr` is out: its destructor would need a second conditional, on a null pointer, and no run here destroys one.
- 2026-12-06 — How the count is booked as its own owner.
  A `shared_ptr` reaches the count through a pointer to `const`, so it is a read-only name and its copies are names of one immunity.
  The counter is changed only through `self`, the count's own pointer to itself, inside the bodies of the copy and the destructor, and `derive` does not step into a body, so the changes post no entry (`count_updates_are_the_owners`).
  Written into the trace, the change through `self` is booked to no name, as the owner's `change` of the count, and refused as a change under loan; through the `shared_ptr`'s pointer it is a write under an immunity, and ill-formed C++, which the machine runs because its member access does not carry the `const` of the pointer.
  So the count's books balance because its changes are hidden in bodies the books do not open: the ledger reads a read-only loan as a promise that the object keeps its value, and the counter is part of the count's value.
- 2026-12-06 — Results.
  The reach of a `shared_ptr` with a copy beside it is itself and its member, the last one's contains the count and the pointee, and the count's contains the pointee (`shared_owner_reach`); the counter reads 1, 2 and 1 as a copy is made and destroyed (`destruction_decrements`).
  `owns`, unchanged, says the count owns the pointee as the `unique_ptr` shape does, and a `shared_ptr` that is not the last owns neither (`count_owns`).
  Of the three facts, a `shared_ptr` keeps the second and the third, and the first only while it is not the last: a reference read through the only one does not outlive its destruction or its assignment, and survives a move (`shared_ptr_warrant`).
  Booked with the claim, the first `shared_ptr` is lent the count read-only and a copy is another name of that loan, given back when it is destroyed; the last copy's destruction destroys the count under its own loan and the books do not balance, as for the `unique_ptr` shape claimed (`shared_copy_is_a_loan`).
  When the last two copies end in one operation the claimed books balance, because [loan-term](#loan-term) asks `owns` in the state before the operation, where neither is the last.
  Without the claim every run balances and nothing is lent.
- 2026-12-06 — The answer to whether a `shared_ptr` lends.
  Under the warrant as stated, no: its type cannot make the claim truly, since the first fact fails at the last copy.
  A `shared_ptr` lends while another copy holds the count and owns when it is the last, and which it is is a fact of the state and not of the type.

---

## warrant-induction

**Question:** Over which runs is the warrant's first fact stated, so that it is a theorem by induction and not a `decide` over three traces?
**Status:** DECIDED 6 December 2026, built 6 December 2026.
**Decision:** Over every trace of a grammar: make a handle from an lvalue, copy it, assign one to another, move from it, read through it, destroy it, interleaved with operations that name neither the referent nor its storage.
The invariant is that the referent is alive and every pointer member of a handle points to it or is null.
Each operation the grammar allows has a frame lemma that `step` preserves the invariant.
The grammar grows only by an operation whose lemma is proved.
The theorem is for the model's handle; for another type it stays the semantic requirement `Lending.warrant` that `#owes` reports.
**Why:** A statement over every run of the machine needs a lemma for all thirty-three operations, and some, `free` and `memcpy` among them, do not preserve the invariant, since they can end the referent or overwrite a pointer with bytes.
The grammar says what a consumer of a handle does, which is what the warrant is about.
What it leaves out is stated by the grammar itself.
If a frame lemma resists, the operation leaves the grammar, the theorem's docstring and this log say so, and the rest lands; the grammar never gains an operation by a `sorry`.
**Decided by:** the author, 6 December 2026, on both points.
**Log:**

- 2026-12-05 — Raised with the draft of [phase 18](plan.md#phase-18-the-term-of-a-loan).
- 2026-12-06 — Decided, in an interview with the author, one entry at a time.
  Nothing is built.
- 2026-12-06 — Built, in `Overload/Lending/EveryRun.lean`: `handle_outlives_every_run` and `owner_fails_some_run`.
  The grammar is `allowed`, a predicate on single operations, with the pointer names the handle side writes fixed by `handleNames` (`w`, `c`, their addresses and member pointers, and `get`'s own `w` and `pp`); every other pointer name is a loan's or the referent's `x`.
  Its operations: `Op.var` of a `Handle` default- or value-initialized or of an `int`; `Op.addr`, `Op.member` and `Op.assign` with a handle-side name for the result or the destination; `Op.loadPtr` into a loan; `Op.storePtr` of a loan or of `x`; `Op.nullPtr`; `Op.read` through any pointer; `Op.call` of `get` into a loan from a handle-side name; `Op.beginBlock` and `Op.endBlock`.
  The handle's operations are fragments of it in `Grammar`: make, copy, assign, move, read through `get`, and destroy at the block's end.
  The invariant is as decided, with the loans added: every loan, every pointer named outside `handleNames`, points to the referent or is null, and the handle side's pointers point anywhere else; the rest is bookkeeping, that no other object is in the referent's region and no name, block or replacement link reaches it.
  Every frame lemma was proved, and no operation was dropped because one resisted.
  Out of the grammar, because the invariant fails across the operation or does not speak of it: the operations that end a lifetime or reuse storage but a block's end, a write through any pointer, a handle onto an object other than the referent, calls of other functions, and references.
  The last but one narrows "assign one to another": an assignment is from a handle holding the referent or nothing, where `Warrant.keeps` assigns from a handle onto a second object.
  The statement is over `run` of `fresh "x" 7` and the trace, and asks of the state it reaches that a read through any loan that is not null is defined and reads 7.

## lending-declaration

**Question:** What is the unit of a lending declaration: a type, or one read of a type, or one alternative?
**Status:** DECIDED 7 December 2026; the case of a sum built 10 December 2026.
**Decision:** A type declares that it lends for its principal read, or not at all, and the declaration has to be true in every state of the type.
A read that can yield any of several alternatives lends only when every alternative it can yield is lent: zero, one or all.
A reference template argument is not a declaration; it is what the type's own constructors test, which is [lending-proxy](#lending-proxy)'s refusal test.
Another side is reached by an adapter that makes it principal, a type with its own declaration.
The three facts of the warrant stay true or false one alternative at a time; what is per type is the declaration, the thing a consumer can ask.
**Why:** The test for it is what `variant` would do, and in general it can do nothing, since which alternative is held is a fact of the state.
`variant<A&, B>` cannot make the claim truly, for the reason a `shared_ptr` that is the last cannot ([shared-owners](#shared-owners)).
The consumers' theory has one value of interest, and reaching another takes an adapter.
The refusal test and the declaration were always written by different people, the wrapper's author and the type's author, and a template argument is visible only to the first.
`Warrant.declared` already asks of the type alone, and every wrapper of the model has one read, so nothing needed building for the rule itself.
**Decided by:** the author, 7 December 2026, in the review of the libraries against the model.
**Log:**

- 2026-12-07 — Decided.
  Two points were added in discussion and accepted: a read over several alternatives lends when all of them are lent, and the warrant's facts stay per alternative while the declaration is per type.
- 2026-12-10 — The case of a sum built, in `Overload/Lending/Sum.lean`.
  `Sum` is `variant<int&, int>` with the owned `int` on the heap, so that both alternatives are reached through one pointer, and its destructor deletes the pointee under `Op.ifZero` when the tag says owned.
  `owns` follows the tag (`owning_follows_the_alternative`).
  The first fact holds in the lent state and fails in the owned one, on the same trace but for the tag, and `Warrant.mayKeep` accepts a claim for the type all the same, so the claim is false and the fault is its (`mixed_sum_cannot_declare`).
  Out: assignment and moves between alternatives, the copy of an owned alternative, and sums of more than two.
  The docstring of `Warrant.declared`, which named a reference template argument as a declaration, was corrected.

## resource-books

**Question:** How are an object's hold on a resource, an allocator's on a memory resource or a scheduler's on an execution context, booked?
**Status:** OPEN.
A first cut is built as a proposal; nothing is decided.
**Proposal:** Two things are booked apart: a *name* for the resource, which is copied freely and needs only that the resource is still there, and a *debt* to it, which has one holder and is settled once, with that resource or one of the same kind.
In the words of [loan-ledger](#loan-ledger) a name is one more name on an immunity, the fact being that the resource has not ended, and a debt is a right.
The books are `Overload/Lending/Resource.lean`.
They stand alone: they import nothing, nothing imports them, the entries are written by hand, and no run of the machine stands beside them.
**Why:** An allocator-aware string holds both a name and debts, and so hides the difference.
A scheduler and a sender hold a name and no debt, and behave differently: a scheduler is assignable where `polymorphic_allocator` is not, and a copy of a sender does not end its loan where a copy of a string does.
[loan-term](#loan-term) books a loan as a right when the pointee type is not `const`.
A `memory_resource*` and a `run_loop*` are both non-`const` and both copied freely, so its books would refuse every copy for a duplicated right.
A name for a resource is not a loan of the resource's value, and needs an entry of its own.
**Decided by:** nobody.
The author asked on 17 December 2026 for the split to be written down as an open entry and for hand-booked traces.
**Open:**

- Whether a name and a debt belong in the ledger of [loan-ledger](#loan-ledger), as entries beside `lend` and `copy`, or stay in books of their own.
- A resource that forgives what it is owed, at its end or by `release()`, as a monotonic arena does.
  Here a resource can only refuse to end while owed, which is what `~run_loop` does by calling `terminate`.
- A debt has no direction here.
  A memory resource lends a block to its client; a run loop borrows an operation from its client.
  Each is booked as one debt, settled before the resource ends and before the holder lets go of its name.
- A resource the type gives outright, the heap behind `std::allocator`, is booked as a resource that never ends.
  Whether its holders take a name at all is not settled.
- Deriving these books from a run, as [loan-term](#loan-term) derives the ledger's, which needs a resource in the machine.
- The work is outside the phases of [the plan](plan.md).

**Log:**

- 2026-12-18 — Raised, and the first cut built on the branch `resource-holding`.
  A value given out of the scope of its arena does not balance, for the debt, and the same value copied to a resource that lasts does (`give_out_of_arena_is_owed`).
  A sender out of the scope of its run loop does not balance, for the name, moved or copied (`sender_out_of_scope_is_named`).
  Between resources of different kinds an assignment that leaves each debt where it is balances, and one that hands the source's debt over does not; between equal ones the hand-over balances (`unequal_give_is_an_own`).
  A holder takes another name once its debts are settled and not before (`name_changes_after_debts`), and one with no debts takes any (`rebind_without_debts`), which is a scheduler's assignment (`scheduler_rebinds`).
  A debt is settled before either side ends (`work_is_settled_first`), and a resource that ends leaves no debt and no name (`finish_leaves_nothing`).
  The C++ behaviour the traces stand for was run outside this repository, on GCC 16.2 and Clang 23 with `beman.execution`, and is not checked here.
