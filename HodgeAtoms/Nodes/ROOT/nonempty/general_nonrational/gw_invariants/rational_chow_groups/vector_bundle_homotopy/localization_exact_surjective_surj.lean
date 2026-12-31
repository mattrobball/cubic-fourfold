module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_open_basis_extends
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_open_cycle_surjective

public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Surjectivity of restriction in the rational cycle quotient localization sequence. -/
@[blueprint "localization_exact_surjective_surj"]
theorem chowLocalizationQuotientSurjective
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K))) (Z₀ : ClosedSubstack X.X)
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hZ : IsDeligneMumford (Z₀.toStackOver X).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (Z₀.toStackOver X) ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack (Z₀.toStackOver X))
    (hU : IsDeligneMumford (Z₀.openComplement X).1.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (Z₀.openComplement X).1 ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack (Z₀.openComplement X).1)
    (hi : IsProperMorphismDMStacks hZ hX (Z₀.inclusionOver X))
    (hj : IsFlatMorphismDMStacks (Z₀.openComplement X).2.left)
    (hjdim : IsPureRelativeDimensionDMStacks (Z₀.openComplement X).2.left 0)
    (k : ℤ) :
    let restrict : (rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 k ⧸
        rationalEquivalenceSubspace K X hX k) →ₗ[ℚ]
      (rationalCycleGroupDMStack (Z₀.openComplement X).1 hU.1 hU.2.1 hU.2.2 k ⧸
        rationalEquivalenceSubspace K (Z₀.openComplement X).1 hU k) :=
      cast (congrArg (fun d => (rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 k ⧸
          rationalEquivalenceSubspace K X hX k) →ₗ[ℚ]
        (rationalCycleGroupDMStack (Z₀.openComplement X).1 hU.1 hU.2.1 hU.2.2 d ⧸
          rationalEquivalenceSubspace K (Z₀.openComplement X).1 hU d)) (Int.add_zero k))
        (FlatPullback K hU hX (Z₀.openComplement X).2 hj 0 hjdim k)
    Function.Surjective restrict := by
  intro restrict
  have hcycle : Function.Surjective (flatPullbackCycleMap hU hX (Z₀.openComplement X).2 hj 0 hjdim
      (flat_pullback_dimension_over_field K hU hX (Z₀.openComplement X).2 hj 0 hjdim) k) :=
    chowLocalizationOpenCycleSurjective (K := K) X Z₀ hX hU hj hjdim k
      (fun W => chowLocalizationOpenBasisExtends (K := K) X Z₀ hX hU hj hjdim k W)
  have hquot : Function.Surjective (FlatPullback K hU hX (Z₀.openComplement X).2 hj 0 hjdim k) := by
    rw [FlatPullback_mkQ (K := K) hU hX (Z₀.openComplement X).2 hj 0 hjdim k]
    intro y
    obtain ⟨δ, rfl⟩ := Submodule.mkQ_surjective
      (p := rationalEquivalenceSubspace K (Z₀.openComplement X).1 hU (k + (0 : ℤ))) y
    obtain ⟨ε, hε⟩ := hcycle δ
    refine ⟨Submodule.Quotient.mk ε, ?_⟩
    rw [Submodule.mapQ_apply, Submodule.mkQ_apply, hε]
  simp only [restrict]
  intro y
  obtain ⟨x, hx⟩ := hquot (cast (congrArg (fun d => (rationalCycleGroupDMStack (Z₀.openComplement X).1 hU.1 hU.2.1 hU.2.2 d ⧸
      rationalEquivalenceSubspace K (Z₀.openComplement X).1 hU d)) (Int.add_zero k)).symm y)
  refine ⟨x, ?_⟩
  convert hx using 1
  · exact (congrArg (fun d => (rationalCycleGroupDMStack (Z₀.openComplement X).1 hU.1 hU.2.1 hU.2.2 d ⧸
        rationalEquivalenceSubspace K (Z₀.openComplement X).1 hU d)) (Int.add_zero k)).symm
  · congr
    all_goals simp
    funext x
    exact (congrArg (fun d => (rationalCycleGroupDMStack (Z₀.openComplement X).1 hU.1 hU.2.1 hU.2.2 d ⧸
        rationalEquivalenceSubspace K (Z₀.openComplement X).1 hU d)) (Int.add_zero k)).symm
  · exact HEq.symm (cast_heq _ _)

end HodgeAtoms.Stack
