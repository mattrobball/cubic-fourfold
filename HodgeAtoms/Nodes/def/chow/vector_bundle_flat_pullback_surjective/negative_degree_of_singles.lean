module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleProj
public import Mathlib.Analysis.Normed.Order.Lattice
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.RingTheory.Ideal.AssociatedGraded

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Linear-algebra reduction for the negative-degree case: if every integral cycle generator
of the target degree lies in the rational-equivalence subspace, then flat pullback from a
negative degree is surjective (the target quotient is trivial). -/
@[blueprint "negative_degree_flat_pullback_surjective_of_singles"]
theorem negativeDegreeFlatPullbackSurjectiveOfSingles
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsSeparatedDMFiniteType X)
    (r : ℕ) (E : StackFiniteLocallyFreeModule X.X)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r E) :
    let V : StackOver (Spec (CommRingCat.of K)) := bundleTotalSpace hX.1 bundle
    let π : StackOver.Hom V X := bundleProj hX.1 bundle
    ∀ (hV : IsSeparatedDMFiniteType V)
      (hf : IsFlatMorphismDMStacks π.left) (hr : IsPureRelativeDimensionDMStacks π.left r)
      (d : ℤ),
      (∀ (W : _),
          (Finsupp.single W (1 : ℚ) : rationalCycleGroupDMStack V hV.1 hV.2.1 hV.2.2 (d + (r : ℤ))) ∈ rationalEquivalenceSubspace K V hV (d + (r : ℤ))) →
        Function.Surjective (FlatPullback K hV hX π hf r hr d) := by
  intro V π hV hf hr d hW y
  have key : ∀ z : rationalCycleGroupDMStack V hV.1 hV.2.1 hV.2.2 (d + (r : ℤ)),
      z ∈ rationalEquivalenceSubspace K V hV (d + (r : ℤ)) := by
    intro z
    induction z using Finsupp.induction_linear with
    | zero => exact Submodule.zero_mem _
    | add a b ha hb => exact Submodule.add_mem _ ha hb
    | single W c =>
        have hsmul : Finsupp.single W c = c • Finsupp.single W (1 : ℚ) := by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [hsmul]
        exact Submodule.smul_mem _ c (hW W)
  obtain ⟨z, hz⟩ := (rationalEquivalenceSubspace K V hV (d + (r : ℤ))).mkQ_surjective y
  have hy : y = 0 := by
    rw [← hz, Submodule.mkQ_apply]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (key z)
  refine ⟨0, ?_⟩
  rw [map_zero]
  exact hy.symm

end HodgeAtoms.Stack
