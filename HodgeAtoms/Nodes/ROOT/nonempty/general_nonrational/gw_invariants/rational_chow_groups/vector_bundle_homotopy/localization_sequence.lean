module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_comparison_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_closed_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_exact_surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_open_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_open_good
public import Mathlib.Algebra.Exact.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends_public.pushforward_descends
public import Mathlib.Analysis.Normed.Order.Lattice

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Localization for rational Chow groups along a closed substack and its open complement. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_sequence"]
theorem chowLocalizationSequence
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K))) (Z₀ : ClosedSubstack X.X)
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X) :
    let B := Spec (CommRingCat.of K)
    let Good (Y : StackOver B) := IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y
    let Z := Z₀.toStackOver X
    let i := Z₀.inclusionOver X
    let U := (Z₀.openComplement X).1
    let j := (Z₀.openComplement X).2
    ∃ (hZ : Good Z) (hU : Good U) (hi : IsProperMorphismDMStacks hZ hX i)
      (hj : IsFlatMorphismDMStacks j.left) (hjdim : IsPureRelativeDimensionDMStacks j.left 0),
      representableOpenImmersion X.X.toSchPseudofunctor U.X.toSchPseudofunctor j.left ∧
      ∀ k : ℤ,
        let R {Y : StackOver B} (hY : Good Y) := rationalEquivalenceSubspace K Y hY k
        let A {Y : StackOver B} (hY : Good Y) (d : ℤ) :=
          rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2 d ⧸
            rationalEquivalenceSubspace K Y hY d
        ∃ hdesc : Submodule.map (cyclePushforward hZ hX i hi k) (R hZ) ≤ R hX,
          let push : A hZ k →ₗ[ℚ] A hX k :=
            (R hZ).mapQ (R hX) (cyclePushforward hZ hX i hi k)
              (Submodule.map_le_iff_le_comap.mp hdesc)
          let restrict : A hX k →ₗ[ℚ] A hU k :=
            cast (congrArg (fun d => A hX k →ₗ[ℚ] A hU d) (Int.add_zero k))
              (FlatPullback K hU hX j hj 0 hjdim k)
          let eZ := (rationalChowQuotientComparison Z hZ k).exists.choose
          let eX := (rationalChowQuotientComparison X hX k).exists.choose
          let eU := (rationalChowQuotientComparison U hU k).exists.choose
          let chowPush := eX.toLinearMap.comp (push.comp eZ.symm.toLinearMap)
          let chowRestrict :=
            cast (congrArg (fun d => rationalChowGroup X.X k →ₗ[ℚ] rationalChowGroup U.X d)
              (Int.add_zero k))
              (rationalChowFlatPullback hU hX j hj 0 hjdim k)
          Function.Exact push restrict ∧ Function.Surjective restrict ∧
            Function.Exact chowPush chowRestrict ∧ Function.Surjective chowRestrict := by
  intro B Good Z i U j
  obtain ⟨hZ, hi⟩ := chowLocalizationClosedProper X Z₀ hX
  have hU : Good U := chowLocalizationOpenGood X Z₀ hX
  have hjopen :
      representableOpenImmersion X.X.toSchPseudofunctor U.X.toSchPseudofunctor j.left :=
    (chowLocalizationOpenFlat X Z₀ hX).2.2
  have hj : IsFlatMorphismDMStacks j.left := (chowLocalizationOpenFlat X Z₀ hX).1
  have hjdim : IsPureRelativeDimensionDMStacks j.left 0 := (chowLocalizationOpenFlat X Z₀ hX).2.1
  refine ⟨hZ, hU, hi, hj, hjdim, hjopen, ?_⟩
  intro k R A
  have hdesc := (pushforward_descends K k).choose hZ hX i hi
  refine ⟨hdesc, ?_⟩
  intro push restrict eZ eX eU chowPush chowRestrict
  have hexact : Function.Exact push restrict :=
    (chowLocalizationExactSurjective X Z₀ hX hZ hU hi hj hjdim k hdesc).1
  have hsurj : Function.Surjective restrict :=
    (chowLocalizationExactSurjective X Z₀ hX hZ hU hi hj hjdim k hdesc).2
  have hchowRestrict : chowRestrict =
      eU.toLinearMap.comp (restrict.comp eX.symm.toLinearMap) :=
    chowLocalizationComparisonTransport X Z₀ hX hU hj hjdim k
  refine ⟨hexact, hsurj, ?_, ?_⟩
  · refine Function.Exact.of_ladder_linearEquiv_of_exact
      (e₁ := eZ) (e₂ := eX) (e₃ := eU) ?_ ?_ hexact
    · apply LinearMap.ext
      intro x
      simp only [chowPush, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply]
    · apply LinearMap.ext
      intro x
      change chowRestrict (eX x) = eU (restrict x)
      rw [hchowRestrict]
      simp
  · rw [hchowRestrict]
    exact eU.surjective.comp (hsurj.comp eX.symm.surjective)

end HodgeAtoms.Stack
