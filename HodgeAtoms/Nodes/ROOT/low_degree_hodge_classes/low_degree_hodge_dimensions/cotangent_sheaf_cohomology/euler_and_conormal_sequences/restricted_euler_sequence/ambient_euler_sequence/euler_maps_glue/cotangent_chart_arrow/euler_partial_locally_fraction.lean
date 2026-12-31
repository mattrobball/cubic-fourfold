module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Basic
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.euler_maps_glue.cotangent_chart_arrow.localization_dual_partial
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.euler_maps_glue.cotangent_chart_arrow.localization_dual_partial.api

/-!
# Euler partials are local fractions of degree -1
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum (Proj.structureSheaf)

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "A" => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ

/-- For a section `r` of `𝒪_{Proj ℂ[x₀,…,x₅]}` over `U`, the pointwise function `y ↦ ∂r(y)/∂x_k ∈ A_y` is locally a
fraction `b / t` with `t` homogeneous of degree `i`, `t ∉ y` and `b` homogeneous of degree `i - 1`
(the quotient rule lowers the degree by one), i.e. it satisfies the local-fraction predicate of `O(-1)`
(`AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.isLocallyFraction`). -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.euler_maps_glue.cotangent_chart_arrow.euler_partial_locally_fraction"]
theorem eulerPartial_isLocallyFraction (k : Fin 6) (U : (Opens (ProjectiveSpectrum.top A))ᵒᵖ)
    (r : (Proj.structureSheaf A).1.obj U) :
    (ProjectiveSpectrum.TwistingSheaf.isLocallyFraction A (-1 : ℤ)).pred
      (fun y : U.unop => (localizationDualPartial y.1 k (r.1 y).val).snd) := by
  intro x
  obtain ⟨V, hx, ι, i, ⟨b, hb⟩, ⟨t, ht⟩, htV, h⟩ := r.2 x
  have partial_mem (p : MvPolynomial (Fin 6) ℂ) {j : ℕ} (hp : p ∈ A j) :
      MvPolynomial.pderiv k p ∈ A (j - 1) := by
    apply (MvPolynomial.mem_homogeneousSubmodule _ _).2
    intro d hd
    rw [MvPolynomial.coeff_pderiv] at hd
    have hdegree := (MvPolynomial.mem_homogeneousSubmodule _ _).1 hp
      (left_ne_zero_of_mul hd)
    simp only [map_add, Finsupp.weight_single, one_smul, Pi.one_apply] at hdegree
    omega
  have quotient_rule (y : V) :
      (localizationDualPartial y.1 k (r.1 (ι y)).val).snd =
        Localization.mk
          (t * MvPolynomial.pderiv k b - b * MvPolynomial.pderiv k t)
          (⟨t, htV y⟩ * ⟨t, htV y⟩) := by
    have hy := h y
    dsimp only at hy
    erw [hy, HomogeneousLocalization.val_mk]
    exact localizationDualPartial_mk_snd y.1 k b t (htV y)
  by_cases hi : i = 0
  · subst i
    have partial_zero (p : MvPolynomial (Fin 6) ℂ) (hp : p ∈ A 0) :
        MvPolynomial.pderiv k p = 0 := by
      have hc := (MvPolynomial.mem_homogeneousSubmodule _ _).1 hp
      rw [← MvPolynomial.totalDegree_zero_iff_isHomogeneous,
        MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hc
      rw [hc, MvPolynomial.pderiv_C]
    obtain ⟨j, hj, s, hs, hsx⟩ := x.1.exists_le_mem_notMem 1
    refine ⟨V ⊓ ProjectiveSpectrum.basicOpen A s, ⟨hx, hsx⟩,
      Opens.infLELeft _ _ ≫ ι, j, j - 1, by omega, 0, ⟨s, hs⟩, fun y ↦ y.2.2, ?_⟩
    intro y
    change (localizationDualPartial y.1 k (r.1 (ι ⟨y.1, y.2.1⟩)).val).snd = _
    rw [quotient_rule ⟨y.1, y.2.1⟩]
    simp [partial_zero b hb, partial_zero t ht, Localization.mk_zero]
  · refine ⟨V, hx, ι, i + i, i + (i - 1), by omega,
      ⟨t * MvPolynomial.pderiv k b - b * MvPolynomial.pderiv k t,
        sub_mem (SetLike.mul_mem_graded ht (partial_mem b hb))
          (SetLike.mul_mem_graded hb (partial_mem t ht))⟩,
      ⟨t * t, SetLike.mul_mem_graded ht ht⟩,
      fun y hm ↦ (y.1.isPrime.mem_or_mem hm).elim (htV y) (htV y),
      quotient_rule⟩

end
