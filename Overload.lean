-- Overload.lean                                                      -*-lean-*-
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Overload.Std
import Overload.Syntax
import Overload.Types
import Overload.Outcome
import Overload.Deduction
import Overload.Generality
import Overload.Constraint
import Overload.Program
import Overload.Arguments
import Overload.Steps
import Overload.Identity
import Overload.Ordering
import Overload.Transitivity
import Overload.Specs
import Overload.Resolution
import Overload.Ranking
import Overload.Virtual
import Overload.Special
import Overload.Aggregate
import Overload.Traits
import Overload.Requires
import Overload.Models
import Overload.Concepts
import Overload.Lookup
import Overload.Environment
import Overload.Separability
import Overload.Erasure
import Overload.Mandates
import Overload.Sfinae
import Overload.Dispatch
import Overload.Units
import Overload.Access
import Overload.Conjunction
import Overload.Scope
import Overload.Names
import Overload.Adl
import Overload.Members
import Overload.ClassTemplates
import Overload.DependentCandidate
import Overload.Emit
import Overload.Object
import Overload.Lending
import Overload.Typeclass
import Overload.Lint

/-!
# Modelling C++ overload resolution in Lean

The root module imports every module of the model and runs the lints over
all of them, so `lake build` fails when a rule is uncited, an axiom
untagged, or a module of the Standard side imports the typeclass side.
The headline theorems are audited here, the Standard side's first and the
encoding's after them.

The model has two sides. `Overload.*` transcribes the Standard: deduction,
substitution, constraints, partial ordering, variable template lookup,
overload resolution, Mandates, translation units, and the theorems about
them. `Overload.Typeclass.*` defines the typeclass encoding of
beman.transpose on top of that and proves its properties. `docs/guide.md`
is the map.
-/

#check_citations
#check_layering

/-! ## The Standard side -/

-- The type categories.
#audit Overload.primary_category_unique
#audit Overload.Trait.answer_not_hard

-- Special member functions and the value nature of a class.
#audit Overload.special_flat
#audit Overload.deleted_flat
#audit Overload.value_nature_flat
#audit Overload.pointer_member_keeps_value_nature
#audit Overload.specialWithin_implicit
#audit Overload.implicit_deleted
#audit Overload.value_nature_iff
#audit Overload.copy_assignment_deleted_iff
#audit Overload.deletion_propagates
#audit Overload.flat_implicit
#audit Overload.trait_is_resolution
#audit Overload.is_convertible_eq_ics
#audit Overload.requires_soft_is_false
#audit Overload.requires_false_stops
#audit Overload.requires_hard_stops
#audit Overload.member_requirement_iff_call
#audit Overload.compound_eq_simple_nested
#audit Overload.compound_eq_simple
#audit Overload.compound_invalid_eq_simple
#audit Overload.compound_noexcept_throwing
#audit Overload.surrogate_example
#audit Overload.operator_beats_surrogate
#audit Overload.surrogates_ambiguous
#audit Overload.instantiate_ground
#audit Overload.member_template_arguments_example
#audit Overload.specialization_members_fixed
#audit Overload.specialization_callee_invocable
#audit Overload.argument_reference_deletes
#audit Overload.lookup_member_requirement_iff_call
#audit Overload.Typeclass.operation_constraint_is_member_call
#audit Overload.Typeclass.derivation_base_accurate
#audit Overload.Typeclass.resolved_operation_example
#audit Overload.Typeclass.inaccurate_oracle_example
#audit Overload.Typeclass.unconstrained_member_hides_derivation_base
#audit Overload.invocable_class_iff_call
#audit Overload.nothrow_invocable_class_invocable
#audit Overload.full_invocable_class

-- Virtual functions, polymorphic and abstract classes.
#audit Overload.virtual_destructor_inherited
#audit Overload.abstract_polymorphic
#audit Overload.hidden_virtual_example
#audit Overload.override_is_correspondence
#audit Overload.overrides_iff
#audit Overload.polymorphic_not_trivial
#audit Overload.abstract_not_constructible
#audit Overload.abstract_by_value_ill_formed

-- Exception specifications.
#audit Overload.implicit_noexcept_from_subobjects
#audit Overload.nothrow_propagates
#audit Overload.override_keeps_noexcept
#audit Overload.copyMoveForm_kind
#audit Overload.dtor_without_specifier_implicit

-- Aggregates.
#audit Overload.aggregate_iff_declarations
#audit Overload.aggregate_elements_are_value
#audit Overload.brace_init_differs_from_default_init
#audit Overload.paren_aggregate_constructible
#audit Overload.conversion_identifies

-- What satisfies and what models.
#audit Overload.models_satisfies
#audit Overload.satisfied_not_modeled_example
#audit Overload.satisfied_not_modeled_verdict
#owes Overload.satisfied_not_modeled_example
#audit Overload.nothrow_destructible_eq
#audit Overload.same_as_symmetric
#audit Overload.regular_refines
#audit Overload.regular_invocable_semantic_only
#audit Overload.regular_laws
#owes Overload.coherence
#owes Overload.stability

-- Deduction and substitution.
#audit Overload.deduceTy_iff
#audit Overload.deduceTy_det
#audit Overload.deduceTy_subst
#audit Overload.deduceTy_most_general
#audit Overload.Val.equivalent_iff
#audit Overload.defaults_hard_absorbing
#audit Overload.constraint_cannot_guard_default
#audit Overload.constraint_soft_shields_function_type
#audit Overload.deduceTemplate_hard_iff
#audit Overload.deduceTemplate_congr

-- Template arguments and their conversion.
#audit Overload.narrowing_iff
#audit Overload.narrowing_constant
#audit Overload.convertedConstant_not_hard
#audit Overload.convertArg_iff
#audit Overload.convertArg_not_hard
#audit Overload.tpo_value
#audit Overload.explicitStep_not_hard
#audit Overload.conversion_soft_shields_call
#audit Overload.explicitStep_converted
#audit Overload.convertArg_erase
#audit Overload.temp_deduct_general_12_example
#audit Overload.slicing_identifies
#audit Overload.reference_keeps_identity

-- Constraints and subsumption.
#audit Overload.Constraint.subsumes_iff
#audit Overload.Constraint.subsumes_refl
#audit Overload.Constraint.subsumes_trans
#audit Overload.Constraint.atLeastAsConstrained_trans
#audit Overload.Constraint.subsumes_satisfied
#audit Overload.Constraint.satisfaction_implication_not_subsumes
#audit Overload.Constraint.subsumes_satisfied_hard
#audit Overload.Constraint.subsumes_example
#audit Overload.Constraint.subsumes_not_antisymm
#audit Overload.Constraint.moreConstrained_asymm
#audit Overload.Constraint.moreConstrained_trans
#audit Overload.satisfied_conjunctionOf
#audit Overload.conjunction_answers
#audit Overload.conjunction_no_hard

-- Partial ordering and partial specialization matching.
#audit Overload.PartialOrdering.moreSpecialized_irrefl
#audit Overload.PartialOrdering.moreSpecialized_asymm
#audit Overload.PartialOrdering.moreSpecialized_trans
#audit Overload.PartialOrdering.moreSpecialized_trans_of
#audit Overload.PartialOrdering.atLeastAsSpecialized_trans
#audit Overload.PartialOrdering.tieBreakApplies_trans
#audit Overload.PartialOrdering.tieBreak_needs_equal_heads
#audit Overload.PartialOrdering.patternMatches_iff
#audit Overload.PartialOrdering.select_iff
#audit Overload.PartialOrdering.mostSpecialized_unique
#audit Overload.PartialOrdering.deduceAll_go_iff
#audit Overload.PartialOrdering.atLeastAsSpecialized_iff
#audit Overload.PartialOrdering.moreSpecialized_iff

-- Variable template lookup.
#audit Overload.coherence
#audit Overload.coherence_ambiguous
#audit Overload.selectInstance_ne_illFormed
#audit Overload.stability
#audit Overload.stability_other_typeclass

-- Overload resolution and the ranking.
#audit Overload.generate_agree_of_no_perfect
#audit Overload.resolve_agree_of_no_perfect
#audit Overload.generate_p3606_suppresses
#audit Overload.generate_differ_implies_perfect
#audit Overload.betterFunction_iff
#audit Overload.bestViable_iff
#audit Overload.resolve_iff
#audit Overload.resolve_congr
#audit Overload.better_iff
#audit Overload.better_asymm
#audit Overload.ics_iff
#audit Overload.explicit_never_implicit
#audit Overload.deduction_ignores_conversion
#audit Overload.conversion_identifies
#audit Overload.ics_one_user_defined
#audit Overload.betterIcs_iff
#audit Overload.betterIcs_asymm
#audit Overload.separability
#audit Overload.separability_step_order
#audit Overload.separability_argument_identity
#audit Overload.separability_argument_conversion
#audit Overload.separability_tie_break_reach
#audit Overload.separability_rank_precedence
#audit Overload.ranking_live

-- The object model: the access judgement, launder, start_lifetime_as, the
-- initialization profile.
#audit Overload.Object.access_iff
#audit Overload.Object.Machine.readThrough_eq
#audit Overload.Object.pointer_ops_agree
#audit Overload.Object.binding_ops_agree
#audit Overload.Object.temporary_ops_agree
#audit Overload.Object.Launder.ptr_launder_6_b
#audit Overload.Object.Launder.ptr_launder_6_c
#audit Overload.Object.Launder.basic_life_10_follows
#audit Overload.Object.Launder.launder_identity_when_replaceable
#audit Overload.Object.Launder.base_not_replaced
#audit Overload.Object.Launder.base_laundered
#audit Overload.Object.Launder.reinterpret_without_lifetime
#audit Overload.Object.Launder.start_lifetime_as_reads_bytes
#audit Overload.Object.Launder.buffer_reuse_undefined
#audit Overload.Object.Launder.buffer_reuse_start_lifetime_as
#audit Overload.Object.Launder.buffer_reuse_memcpy
#audit Overload.Object.Profile.not_sound
#audit Overload.Object.Profile.not_complete
#audit Overload.Object.Profile.accepted_hazards_hazard
#audit Overload.Object.Profile.rejected_safe_defined
#audit Overload.Object.Profile.vacuous_initialization_begins_lifetime
#audit Overload.Object.Profile.determinate_outside_lifetime
#audit Overload.Object.P4222.launder_example_accepted
#audit Overload.Object.P4222.launder_example_undefined
#audit Overload.Object.P4222.base_replaced_undefined
#audit Overload.Object.P4222.union_inactive_undefined
#audit Overload.Object.P4222.type_pun_undefined
#audit Overload.Object.P4222.buffer_reuse_undefined
#audit Overload.Object.P4222.start_lifetime_as_unannotated_undefined
#audit Overload.Object.P4222.start_lifetime_as_annotated
#audit Overload.Object.P4222.accepted_hazards
#audit Overload.Object.P4222.rejected_safe
#audit Overload.Object.P4222.guarantee_fails
#audit Overload.Object.P4222.now_init_identity
#audit Overload.Object.P4416.ref8_now_init_after_construct_at
#audit Overload.Object.P4416.start_lifetime_as_malloc_rejected
#audit Overload.Object.P4416.start_lifetime_as_ends_old
#audit Overload.Object.P4416.destroy_then_delete
#audit Overload.Object.P4416.buffer_reuse_initialized
#audit Overload.Object.P4416.memcpy_init
#audit Overload.Object.P4416.uninit_scope_exit
#audit Overload.Object.P4416.accepted_hazards
#audit Overload.Object.P4416.rejected_safe
#audit Overload.Object.P4416.guarantee_fails
#audit Overload.Object.Functions.bodies
#audit Overload.Object.Functions.must_init_works
#audit Overload.Object.Functions.callee_destroys_then_destroy
#audit Overload.Object.Functions.callee_destroys_then_read
#audit Overload.Object.Functions.callee_resets
#audit Overload.Object.Functions.now_init_hole
#audit Overload.Object.Functions.accepted_hazards
#audit Overload.Object.deref_agrees
#audit Overload.Object.deref_shape
#audit Overload.Object.destroy_agrees
#audit Overload.Object.writeTail_agrees
#audit Overload.Object.write_agrees
#audit Overload.Object.reuse_agrees
#audit Overload.Object.reuse_shape
#audit Overload.Object.createAfter_agrees
#audit Overload.Object.createObject_agrees
#audit Overload.Object.Construction.w_reads_member_before_init
#audit Overload.Object.Construction.mem_init_order_is_declaration_order
#audit Overload.Object.Construction.alive_after_constructor
#audit Overload.Object.Construction.r_body_reads_unset_member
#audit Overload.Object.Construction.w_accepted_undefined
#audit Overload.Object.Construction.q_read_outside_rejected
#audit Overload.Object.Construction.marked_member_named
#audit Overload.Object.Construction.accepted_hazards
#audit Overload.Object.Destruction.body_reads_members
#audit Overload.Object.Destruction.nothing_survives
#audit Overload.Object.Destruction.body_cannot_destroy_again
#audit Overload.Object.Destruction.member_destroyed_twice
#audit Overload.Object.Destruction.member_recreated_in_body
#audit Overload.Object.Destruction.delete_runs_body
#audit Overload.Object.Destruction.member_after_destructor
#audit Overload.Object.Destruction.explicit_then_block_exit
#audit Overload.Object.Destruction.destroyed_by_is_the_object_and_its_subobjects
#audit Overload.Object.Pointers.stored_pointer_loads
#audit Overload.Object.Pointers.value_initialized_is_null
#audit Overload.Object.Pointers.uninitialized_pointer
#audit Overload.Object.Pointers.release_invalidates_held
#audit Overload.Object.Pointers.copy_carries_pointer
#audit Overload.Object.Pointers.memcpy_carries_pointer
#audit Overload.Object.Pointers.assignment_rebinds
#audit Overload.Object.Pointers.owner_deletes
#audit Overload.Object.Pointers.handle_deletes_nothing
#audit Overload.Object.Pointers.copied_owner_deletes_twice
#audit Overload.Object.Pointers.give_then_both_destroyed
#audit Overload.forwarding_reference_is_not_rvalue
#audit Overload.Object.Reference.named_rvalue_reads_lvalue
#audit Overload.Object.Reference.reference_member_reads_lvalue
#audit Overload.Object.Reference.reference_member_ignores_holder
#audit Overload.Object.Reference.object_member_follows_holder
#audit Overload.Object.Reference.named_rvalue_does_not_bind_rvalue
#audit Overload.Object.Reference.return_by_name_gives
#audit Overload.Object.Reference.collapse_table
#audit Overload.Object.References.reference_is_no_object
#audit Overload.Object.References.use_is_use_of_referent
#audit Overload.Object.References.assignment_writes_referent
#audit Overload.Object.References.reference_member_has_no_layout
#audit Overload.Object.References.reference_ends_with_block
#audit Overload.Object.References.dangling_reference
#audit Overload.Object.References.dangling_reference_member
#audit Overload.Object.References.member_binding_ends_with_holder
#audit Overload.Object.References.binds_outside_lifetime
#audit Overload.Object.References.null_reference
#audit Overload.Object.References.callee_cannot_name_callers_reference
#audit Overload.Object.References.direct_binding
#audit Overload.Object.References.const_reference_is_a_view
#audit Overload.Object.References.reference_member_must_be_bound
#audit Overload.Object.References.reference_member_deletes_assignment
#audit Overload.Object.References.named_rvalue_does_not_bind_rvalue
#audit Overload.Object.References.named_rvalue_binds_lvalue
#audit Overload.Object.References.rvalue_member_of_rvalue_reads_lvalue
#audit Overload.Object.References.collapsed_declaration
#audit Overload.Object.References.plain_reference_uses_no_special_case
#audit Overload.Object.Reference.fates
#audit Overload.Object.Temporaries.temporary_ends_with_full_expression
#audit Overload.Object.Temporaries.extended_temporary_persists
#audit Overload.Object.Temporaries.extended_temporary_ends_with_reference
#audit Overload.Object.Temporaries.rvalue_reference_extends
#audit Overload.Object.Temporaries.member_of_temporary_extends_whole
#audit Overload.Object.Temporaries.converted_binding_is_a_copy
#audit Overload.Object.Temporaries.moved_temporary_dangles
#audit Overload.Object.Temporaries.parameter_binding_does_not_extend
#audit Overload.Object.Temporaries.passed_through_dangles
#audit Overload.Object.Temporaries.braced_aggregate_extends
#audit Overload.Object.Temporaries.new_initializer_dangles
#audit Overload.Object.Temporaries.parenthesized_aggregate_dangles
#audit Overload.Object.Temporaries.mem_initializer_temporary
#audit Overload.Object.Temporaries.default_member_initializer_temporary
#audit Overload.Object.Temporaries.mem_initializer_to_member
#audit Overload.Object.Temporaries.returned_temporary
#audit Overload.Object.Temporaries.trait_matches_machine
#audit Overload.Object.Temporaries.reference_member_extends_recursively
#audit Overload.Object.Temporaries.cast_extends
#audit Overload.Object.Temporaries.base_of_temporary_extends_whole
#audit Overload.Object.Temporaries.backing_array_extends
#audit Overload.Object.Temporaries.for_range_extends
#audit Overload.Object.Temporaries.structured_binding_temporaries_end
#audit Overload.Program.scalar_conversion_binds_temporary
#audit Overload.Lending.Owning.owns_self
#audit Overload.Lending.Owning.owns_subobjects
#audit Overload.Lending.Owning.does_not_own_sibling
#audit Overload.Lending.Owning.member_does_not_own_holder
#audit Overload.Lending.Owning.ended_owns_nothing
#audit Overload.Lending.Held.owns_through_pointer
#audit Overload.Lending.Held.handle_does_not_own
#audit Overload.Lending.Held.same_members_different_owning
#audit Overload.Lending.Held.ownership_transitive
#audit Overload.Lending.Held.loan_cuts_ownership
#audit Overload.Lending.Held.give_keeps_owner
#audit Overload.Lending.Held.copy_makes_two_owners
#audit Overload.Lending.Referred.reference_member_does_not_own
#audit Overload.Lending.Referred.referent_outlives_holder
#audit Overload.Lending.Referred.reference_and_handle_differ_in_assignment
#audit Overload.Lending.Extended.extended_reference_owns
#audit Overload.Lending.Extended.lvalue_reference_does_not_own
#audit Overload.Lending.Extended.parameter_reference_does_not_own
#audit Overload.Lending.supplied_object_gives
#audit Overload.Lending.supplied_reference_reads_lvalue
#audit Overload.Lending.supplied_rvalue_reference_reads_lvalue
#audit Overload.Lending.handle_read_ignores_qualification
#audit Overload.Lending.Warrant.handle_keeps_the_warrant
#audit Overload.Lending.Warrant.owner_breaks_the_first_fact
#audit Overload.Lending.Warrant.box_warrants_nothing
#audit Overload.Lending.Warrant.mutable_loan_is_shared
#audit Overload.Lending.Warrant.consumer_safe_under_warrant
#audit Overload.Lending.Warrant.false_warrant_is_the_fault
#audit Overload.Lending.Warrant.unclaimed_is_refused
#audit Overload.Lending.EveryRun.handle_outlives_every_run
#audit Overload.Lending.EveryRun.owner_fails_some_run
#audit Overload.Lending.EveryRun.Inv.exec
#audit Overload.Lending.EveryRun.Grammar.keeps_runs
#audit Overload.Lending.Shared.shared_owner_reach
#audit Overload.Lending.Shared.destruction_decrements
#audit Overload.Lending.Shared.count_owns
#audit Overload.Lending.Shared.shared_ptr_warrant
#audit Overload.Lending.Sum.owning_follows_the_alternative
#audit Overload.Lending.Sum.mixed_sum_cannot_declare
#audit Overload.Program.reference_constructs_from_temporary_cases
#audit Overload.Lending.lent_source_tested_as_lvalue
#audit Overload.Lending.Proxy.accepted_hazards_accepted
#audit Overload.Lending.Proxy.accepted_hazards_hazard
#audit Overload.Lending.Proxy.accepted_hazards_reasons
#audit Overload.Lending.Proxy.proxy_not_sound
#audit Overload.Lending.Proxy.refused_safe
#audit Overload.Lending.Proxy.proxy_not_complete
#audit Overload.Lending.Proxy.refusal_on_argument_not_on_accessor
#audit Overload.Lending.Proxy.same_types_different_term
#audit Overload.Lending.Proxy.trait_cannot_tell_handle_from_self
#audit Overload.Lending.Proxy.declaration_not_sound
#audit Overload.Lending.Proxy.declaration_not_complete
#audit Overload.Lending.Proxy.each_refuses_what_the_other_accepts
#audit Overload.Lending.Proxy.rules_together
#audit Overload.Lending.Proxy.both_not_sound
#audit Overload.Lending.Proxy.both_not_complete
#audit Overload.Lending.Ledger.ledger_accepts_read_only_loans
#audit Overload.Lending.Ledger.booked_are_the_lends
#audit Overload.Lending.Ledger.ledger_refuses_change_under_loan
#audit Overload.Lending.Ledger.ledger_refuses_destruction_under_loan
#audit Overload.Lending.Ledger.ledger_states_the_term
#audit Overload.Lending.Ledger.ledger_accepts_one_mutable_loan
#audit Overload.Lending.Ledger.ledger_rejects_copied_mutable_loan
#audit Overload.Lending.Ledger.shared_mutable_has_no_entry
#audit Overload.Lending.Ledger.copied_immunity_is_one_loan
#audit Overload.Lending.Ledger.loan_is_out_until_the_last_name
#audit Overload.Lending.Ledger.derived_books_agree
#audit Overload.Lending.Ledger.derived_reasons
#audit Overload.Lending.Ledger.derived_copy_read
#audit Overload.Lending.Ledger.derived_proxy_books
#audit Overload.Lending.Ledger.handle_term_ends_with_last_name
#audit Overload.Lending.Ledger.binding_term_is_reference_lifetime
#audit Overload.Lending.Ledger.extended_temporary_term
#audit Overload.Lending.Ledger.false_claim_books_a_loan
#audit Overload.Lending.Ledger.loaded_read_outlives_its_name
#audit Overload.Lending.Ledger.shared_copy_is_a_loan
#audit Overload.Lending.Ledger.count_updates_are_the_owners
#audit Overload.Lending.Resource.give_out_of_arena_is_owed
#audit Overload.Lending.Resource.sender_out_of_scope_is_named
#audit Overload.Lending.Resource.work_is_settled_first
#audit Overload.Lending.Resource.unequal_give_is_an_own
#audit Overload.Lending.Resource.name_changes_after_debts
#audit Overload.Lending.Resource.scheduler_rebinds
#audit Overload.Lending.Resource.rebind_without_debts
#audit Overload.Lending.Resource.finish_leaves_nothing
#owes Overload.Lending.Warrant.consumer_safe_under_warrant
#owes Overload.Lending.Warrant.false_warrant_is_the_fault
#owes Overload.Lending.Warrant.handle_keeps_the_warrant

-- Erasing derivation, Mandates, SFINAE, dispatch, access.
#audit Overload.inheritance_erasure
#audit Overload.derives_erase
#audit Overload.standardIcs_erase
#audit Overload.better_erase
#audit Overload.allBases_erase
#audit Overload.mandate_inertness
#audit Overload.mandate_inertness_index
#audit Overload.invoke_selected
#audit Overload.invoke_of_selected
#audit Overload.constraint_promotion
#audit Overload.deduceTemplate_promote
#audit Overload.promotion_reorders
#audit Overload.deduceTemplate_enableIf
#audit Overload.sfinae_requires
#audit Overload.sfinae_requires_resolve
#audit Overload.sfinae_loses_subsumption
#audit Overload.sfinae_unshielded
#audit Overload.dispatch_styles
#audit Overload.dispatch_hard_condition
#audit Overload.call_eq_invoke
#audit Overload.protected_base_selected_ill_formed
#audit Overload.protected_base_deduced_ill_formed

-- Correspondence and the overload set.
#audit Overload.corresponds_iff
#audit Overload.scopesWellFormed_iff
#audit Overload.overloadSet_pairwise
#audit Overload.overloadSet_eq_candidates
#audit Overload.redeclaration_inert
#audit Overload.redeclaration_inert_resolve
#audit Overload.redeclaration_inert_invoke
#audit Overload.candidates_redeclaration_ambiguous
#audit Overload.scope_scope_4_example
#audit Overload.object_function_conflict

-- Name lookup.
#audit Overload.singleSearch_iff
#audit Overload.unqualifiedSearch_iff
#audit Overload.inner_hides_outer
#audit Overload.unqualifiedSearch_scope
#audit Overload.hiding_example

-- Argument-dependent lookup.
#audit Overload.associatedEntities_iff
#audit Overload.adl_iff
#audit Overload.object_suppresses_adl
#audit Overload.adl_functions
#audit Overload.adl_scope

-- Member lookup and the call on an object.
#audit Overload.lookupSet_iff
#audit Overload.derived_member_hides_base
#audit Overload.ambiguous_bases_example
#audit Overload.hiding_member_example
#audit Overload.object_call_candidates
#audit Overload.deduceTemplate_at
#audit Overload.resolve_at_single
#audit Overload.callAt_eq_call_global
#audit Overload.hiding_call_example
#audit Overload.argdep_1_example
#audit Overload.free_function_admits_adl

-- Translation units.
#audit Overload.verdicts_single
#audit Overload.missing_instance_verdict
#audit Overload.late_instance_verdict
#audit Overload.late_insertion_verdict
#audit Overload.callAt_insert_after
#audit Overload.registry_verdicts
#audit Overload.registry_verdicts_single
#audit Overload.registry_late_verdict
#audit Overload.odr_verdict_implies_verdict
#audit Overload.odr_mismatch_example
#audit Overload.dependentVerdicts_single
#audit Overload.object_design_no_adl_verdict
#audit Overload.object_design_one_meaning
#audit Overload.later_function_verdict
#audit Overload.late_adl_overload_verdict
#audit Overload.temp_res_general_1_example

/-! ## What the traits rest on

`#rests_on` lists the sentences a judgement unfolds through. A trait
whose list reaches past its own paragraph is a theorem of those rules;
one whose list is its own paragraph alone is primitive; one that
consults an oracle rests on what the environment says. -/

#rests_on Overload.Program.convertible
#rests_on Overload.Program.constructible
#rests_on Overload.Program.triviallyCopyableClass
#rests_on Overload.Program.abstract
#rests_on Overload.Program.nothrowSwappable
#rests_on Overload.Program.braceInit
#rests_on Overload.Ty.isScalar
#rests_on Overload.Program.normalize
#rests_on Overload.Program.requirementsHold

/-! ## The typeclass encoding -/

-- The operation object and its routes.
#audit Overload.Typeclass.fmapObject_outcome
#audit Overload.Typeclass.fmapObject_deduce
#audit Overload.Typeclass.call_stability
#audit Overload.Typeclass.pinned_deduce
#audit Overload.Typeclass.unpinned_deduce
#audit Overload.Typeclass.byValue_omitted_outcome
#audit Overload.Typeclass.byValue_passed

-- Inheritance between instance types.
#audit Overload.Typeclass.rank_beats_refinement
#audit Overload.Typeclass.erasure_needs_exact_type
#audit Overload.Typeclass.derived_class_deduction
#audit Overload.Typeclass.superclass_identity

-- Translation units.
#audit Overload.Typeclass.operation_object_not_separated
#audit Overload.Typeclass.byValue_separated
#audit Overload.Typeclass.call_stability_unit

-- Members, arity, algorithms.
#audit Overload.Typeclass.fmapObject_member
#audit Overload.Typeclass.member_transfer
#audit Overload.Typeclass.ofProgram_member
#audit Overload.Typeclass.inaccurate_member_ill_formed
#audit Overload.Typeclass.arity_disjoint_soft
#audit Overload.Typeclass.call_stability_arity
#audit Overload.Typeclass.arity_order_matters
#audit Overload.Typeclass.algorithm_transfer
#audit Overload.Typeclass.algorithm_accurate
#audit Overload.Typeclass.call_order_matters

-- What lookup finds for the operation object.
#audit Overload.Typeclass.object_design_candidates
#audit Overload.Typeclass.opClass_candidates
#audit Overload.Typeclass.call_stability_object
#audit Overload.Typeclass.unconstrained_member_hides_constrained

-- The encoding's constant parameters: leak 4 as a theorem, and what closes it.
#audit Overload.Typeclass.value_route_slices
#audit Overload.Typeclass.pin_keeps_identity
#audit Overload.Typeclass.value_route_needs_structural

-- A conversion between instance types.
#audit Overload.placeholder_reference_refuses_value
#audit Overload.Typeclass.conversion_invisible_to_deduction
#audit Overload.Typeclass.conversion_loses_rank
#audit Overload.Typeclass.converting_sites_ambiguous
#audit Overload.Typeclass.converted_instance_temporary
#audit Overload.Typeclass.value_route_identifies_converted
#audit Overload.Typeclass.explicit_conversion_dead

-- The value nature of an instance type, and what a constraint owes.
#audit Overload.Typeclass.instance_shape_regular
#audit Overload.Typeclass.reference_member_instance
#audit Overload.Typeclass.nested_reference_instance
#audit Overload.Typeclass.copy_constraint_shields
#audit Overload.Typeclass.refinement_normalizes
#audit Overload.Typeclass.refinement_selects
#audit Overload.Typeclass.member_probe_accurate
#audit Overload.Typeclass.virtual_instance_costs
#audit Overload.Typeclass.abstract_instance_by_reference
#audit Overload.Typeclass.instance_nothrow
#audit Overload.Typeclass.nothrow_copy_constraint
#audit Overload.Typeclass.instance_is_aggregate

-- The typeclass laws as semantic requirements.
#audit Overload.Typeclass.monad_laws
#audit Overload.Typeclass.superclass_coherence_owed
#audit Overload.Typeclass.shape_without_laws
#owes Overload.Typeclass.superclass_coherence_owed
#owes Overload.Typeclass.call_stability
#owes Overload.Typeclass.superclass_identity
