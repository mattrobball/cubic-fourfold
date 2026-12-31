module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order_public.instPartialOrder
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iter
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_chow_quotient_comparison
import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_inclusion_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_closed_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_open_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_open_good
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_kernel_closed_preimage_of_contained
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.first_chern_chow_operation_iter_proper_pushforward

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- The iterated first Chern cap of an integral generator admits a cycle representative
supported on that generator. Compute the cap on the closed substack and push it forward. -/
@[blueprint "first_chern_chow_iter_closed_support"]
theorem firstChernChowOperationIter_closedSupport
    {K : Type u} [Field K] {X : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X)
    (L : SheafOfModules.{u + 1} (structureSheaf X.X.toSchPseudofunctor))
    [hL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor) L]
    (e : ℕ) (m : ℤ)
    (Z : {Z : IntegralClosedSubstack X //
      Z.dimension = WithBot.some (Int.toNat m : ℕ∞) ∧ 0 ≤ m}) :
    ∃ γ : rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 (m - (e : ℤ)),
      (rationalChowQuotientComparison X hX (m - (e : ℤ))).exists.choose
          (Submodule.Quotient.mk γ) =
        firstChernChowOperationIter X hX L e m
          ((rationalChowQuotientComparison X hX m).exists.choose
            (Submodule.Quotient.mk (Finsupp.single Z (1 : ℚ)))) ∧
      ∀ V ∈ γ.support, V.1.W ≤ Z.1.W := by
  let A := Z.1.W.toStackOver X
  let i := Z.1.W.inclusionOver X
  obtain ⟨hA, hi⟩ := chowLocalizationClosedProper X Z.1.W hX
  obtain ⟨hj, hjdim, _⟩ := chowLocalizationOpenFlat X Z.1.W hX
  obtain ⟨W, hW⟩ := chowLocalizationKernelClosedPreimageOfContained X Z.1.W hX hA
    (chowLocalizationOpenGood X Z.1.W hX) hi hj hjdim m Z le_rfl
  let δ := (rationalChowQuotientComparison A hA m).exists.choose
    (Submodule.Quotient.mk (Finsupp.single W (1 : ℚ)))
  have hδ : chowProperPushforward K m hA hX i hi δ =
      (rationalChowQuotientComparison X hX m).exists.choose
        (Submodule.Quotient.mk (Finsupp.single Z (1 : ℚ))) := by
    dsimp only [δ, i, A]
    rw [chowProperPushforward_cycleClass, hW]
  let Li := rationalSectionPullbackTarget i.left hA.1 hX.1 L
  have : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf A.X.toSchPseudofunctor) Li :=
    isInvertible_rationalSectionPullbackTarget i.left hA.1 hX.1 L hL
  let η := firstChernChowOperationIter A hA Li e m δ
  let d := (rationalChowQuotientComparison A hA (m - (e : ℤ))).exists.choose
  obtain ⟨β, hβ⟩ := Submodule.mkQ_surjective
    (rationalEquivalenceSubspace K A hA (m - (e : ℤ))) (d.symm η)
  have hη : d (Submodule.Quotient.mk β) = η :=
    (congrArg d hβ).trans (d.apply_symm_apply η)
  refine ⟨cyclePushforward hA hX i hi (m - (e : ℤ)) β, ?_,
    cyclePushforward_closedInclusion_support hX Z.1 hA hi _ β⟩
  rw [← chowProperPushforward_cycleClass, ← hδ]
  exact (congrArg (chowProperPushforward K (m - (e : ℤ)) hA hX i hi) hη).trans
    (firstChernChowOperationIter_properPushforward hA hX i hi L e m δ)

end HodgeAtoms.Stack
