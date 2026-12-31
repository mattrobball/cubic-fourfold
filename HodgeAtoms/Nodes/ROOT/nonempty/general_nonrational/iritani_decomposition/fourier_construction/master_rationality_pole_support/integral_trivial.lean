module

public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_unit
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.constant_rank_ordinary.reduction
import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iso
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_divisor.first_chern_on_integral
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_module_has_rank_one_is_invertible
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale_hasRank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_kernel_closed_preimage_of_contained
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_sequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.stack_finite_locally_free_to_etale_unit_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.first_chern_chow_operation_unit_eq_zero

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- It suffices to trivialize the line separately on integral closed substacks.
In particular no extension of a trivialization across nilpotents is required. -/
theorem firstChernChowOperation_zero_of_integral_trivial {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K))) (hX : IsSeparatedDMFiniteType X)
    (L : StackFiniteLocallyFreeModule X.X)
    (hL : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (L.pullback x).rank t = 1)
    [iL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale L)]
    (triv : ∀ Z : IntegralClosedSubstack X,
      Nonempty ((stackFiniteLocallyFree_pullback (Z.W.inclusionOver X).left L).carrier ≅
        (stackFiniteLocallyFree_unit (Z.W.toStackOver X).X).carrier))
    (m : ℤ) : firstChernChowOperation X hX (stackFiniteLocallyFree_toEtale L) m = 0 := by
  apply rationalChowGroup_linearMap_ext hX m
  intro Z
  obtain ⟨hY, hU, hj, hjf, hjd, -, -⟩ := chowLocalizationSequence X Z.1.W hX
  let Y := Z.1.W.toStackOver X
  let j := Z.1.W.inclusionOver X
  obtain ⟨w, hw⟩ := chowLocalizationKernelClosedPreimageOfContained X Z.1.W hX hY hU hj hjf hjd m Z
    le_rfl
  let β := (rationalChowQuotientComparison Y hY m).exists.choose
    (Submodule.Quotient.mk (Finsupp.single w 1))
  have hβ : chowProperPushforward K m hY hX j hj β =
      (rationalChowQuotientComparison X hX m).exists.choose
        (Submodule.Quotient.mk (Finsupp.single Z 1)) :=
    (chowProperPushforward_cycleClass hY hX j hj m _).trans
      (congrArg (fun c => (rationalChowQuotientComparison X hX m).exists.choose
        (Submodule.Quotient.mk c)) hw)
  let M := stackFiniteLocallyFree_pullback j.left L
  have iM := etaleModuleHasRank_one_isInvertible _
    (stackFiniteLocallyFree_toEtale_hasRank hY.1 M 1
      (fun x t => hL ((Pseudofunctor.CoGrothendieck.map j.left).obj x) t))
  obtain ⟨e⟩ := triv Z.1
  obtain ⟨e₁⟩ := stackFiniteLocallyFree_toEtale_nonempty_iso e
  obtain ⟨e₂⟩ := stackFiniteLocallyFree_toEtale_unit_iso (Y := Y.X)
  have hu := TauCeti.SheafOfModules.IsInvertible.of_iso
    (R := structureSheaf Y.X.toSchPseudofunctor) (M := stackFiniteLocallyFree_toEtale M)
    (N := SheafOfModules.unit (structureSheaf Y.X.toSchPseudofunctor)) (e₁ ≪≫ e₂)
  have hz : firstChernChowOperation Y hY (stackFiniteLocallyFree_toEtale M) m β = 0 :=
    (LinearMap.congr_fun (@firstChernChowOperation_iso K _ Y hY _ _ iM hu (e₁ ≪≫ e₂) m) β).trans
      (firstChernChowOperation_unit_eq_zero Y hY m β)
  rw [LinearMap.zero_apply, ← hβ,
    @firstChernChowOperation_pushforward_toEtale K _ Y X hY hX j hj L iL iM m β]
  exact (congrArg (chowProperPushforward K (m - 1) hY hX j hj) hz).trans (map_zero _)

end HodgeAtoms.Stack
