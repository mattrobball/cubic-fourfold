module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.rational_equivalence_subspace
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.vectorBundleZeroSectionOver

import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle_scaling_curve.vector_bundle_below_rank_principal_multiple
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.rational_equivalence_subspace.api

public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Zero-section step for the below-rank triviality of a globally trivial bundle: in degree
`d + r` with `d < 0 ≤ d + r`, every rational cycle on the base pushed forward along the zero
section is rationally trivial on the total space. Each integral generator is cut out by the
coordinate function on a fibre-line curve over it, using a coordinate direction of the trivial
bundle. -/
@[blueprint "vector_bundle_below_rank_cycle_trivial_bundle.zero_section"]
theorem vectorBundleBelowRankCycleTrivialBundleZeroSection
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (r : ℕ) (E : StackFiniteLocallyFreeModule X.X)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r E)
    (htriv : E.carrier ≅
      CategoryTheory.Limits.limit (CategoryTheory.Discrete.functor
        (fun _ : ULift.{u} (Fin r) => _root_.SheafOfModules.unit
          (TauCeti.SheafOfModules.ringCatSheaf
            (StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor X.X.isGroupoid))))) :
    let V : StackOver (Spec (CommRingCat.of K)) := ⟨bundle.total, bundle.proj.vcomp X.toBase⟩
    let π : StackOver.Hom V X := Over.homMk bundle.proj rfl
    ∀ (hV : IsDeligneMumford V.X ∧
          dmFiniteTypeProperStacks.IsSeparatedStack V ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack V)
      (h0 : IsProperMorphismDMStacks hX hV (vectorBundleZeroSectionOver X hX.1 E bundle))
      (d : ℤ) (hd : d < 0) (hd0 : 0 ≤ d + (r : ℤ))
      (u : rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 (d + (r : ℤ))),
        cyclePushforward hX hV (vectorBundleZeroSectionOver X hX.1 E bundle) h0
            (d + (r : ℤ)) u
          ∈ rationalEquivalenceSubspace K V hV (d + (r : ℤ)) := by
  classical
  intro V π hV h0 d hd hd0 u
  let m := d + (r : ℤ)
  let R := rationalEquivalenceSubspace K V hV m
  -- Work on the resulting cycle. Its generators may even be supported on the zero section.
  refine Finsupp.induction_linear (motive := fun a => a ∈ R) _ (R.zero_mem)
    (fun _ _ ha hb => R.add_mem ha hb) ?_
  intro W q
  obtain ⟨Z, hZ, ν, f, c, hc, heq⟩ :=
    vectorBundleBelowRankPrincipalMultiple X hX r E bundle htriv hV m (by dsimp [m]; omega) W
  have h : c • Finsupp.single W (1 : ℚ) ∈ R := by
    rw [← heq]
    dsimp only [R]
    rw [rationalEquivalenceSubspace_eq]
    exact Submodule.subset_span ⟨Z, hZ, ν, f, rfl⟩
  have hq := R.smul_mem (q * c⁻¹) h
  rwa [smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one, Finsupp.smul_single,
    smul_eq_mul, mul_one] at hq

end HodgeAtoms.Stack
