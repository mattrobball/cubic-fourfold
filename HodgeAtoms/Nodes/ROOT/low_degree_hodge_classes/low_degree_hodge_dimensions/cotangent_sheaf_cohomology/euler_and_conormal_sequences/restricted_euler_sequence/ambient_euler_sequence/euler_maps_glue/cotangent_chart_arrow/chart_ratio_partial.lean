module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Basic
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.euler_maps_glue.cotangent_chart_arrow.proj_euler_derivation
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.euler_maps_glue.cotangent_chart_arrow.localization_dual_partial.api
import all HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.euler_maps_glue.cotangent_chart_arrow.proj_euler_derivation

/-!
# Euler partials of the chart ratio
-/

public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum (Proj.structureSheaf)

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "A" => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ

/-- The chart ratio `uᵢⱼ = xᵢ/xⱼ` on `Uⱼ = D₊(xⱼ)`: its `k`-th Euler partial is
`∂uᵢⱼ/∂x_k = (δ_{ki} - δ_{kj} uᵢⱼ) · (1/xⱼ)`, pointwise on `Uⱼ`. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.euler_maps_glue.cotangent_chart_arrow.chart_ratio_partial"]
theorem projEulerDerivation_chartRatio (i j k : Fin 6) (y : Proj.basicOpen A (MvPolynomial.X j)) :
    ((projEulerDerivation k).d (X := Opposite.op (Proj.basicOpen A (MvPolynomial.X j)))
        ((Proj.awayToSection A (MvPolynomial.X j)).hom
          (HomogeneousLocalization.Away.mk A
            ((MvPolynomial.mem_homogeneousSubmodule 1 (MvPolynomial.X j)).2
              (MvPolynomial.isHomogeneous_X (R := ℂ) j))
            1 (MvPolynomial.X i)
            ((MvPolynomial.mem_homogeneousSubmodule 1 (MvPolynomial.X i)).2
              (MvPolynomial.isHomogeneous_X (R := ℂ) i))))).1 y =
      ((if k = i then 1 else 0) -
          (if k = j then Localization.mk (MvPolynomial.X i) ⟨MvPolynomial.X j, y.2⟩ else 0)) *
        Localization.mk 1 ⟨MvPolynomial.X j, y.2⟩ := by
  let _ := y.1.isPrime
  have hval :
      (((Proj.awayToSection A (MvPolynomial.X j)).hom
        (HomogeneousLocalization.Away.mk A
          ((MvPolynomial.mem_homogeneousSubmodule 1 (MvPolynomial.X j)).2
            (MvPolynomial.isHomogeneous_X (R := ℂ) j))
          1 (MvPolynomial.X i)
          ((MvPolynomial.mem_homogeneousSubmodule 1 (MvPolynomial.X i)).2
            (MvPolynomial.isHomogeneous_X (R := ℂ) i)))).1 y).val =
      Localization.mk (MvPolynomial.X i)
        ⟨MvPolynomial.X j, (Proj.mem_basicOpen A (MvPolynomial.X j) y.1).mp y.2⟩ := by
    change Localization.mk (MvPolynomial.X i)
        ⟨MvPolynomial.X j ^ 1, _⟩ =
      Localization.mk (MvPolynomial.X i) ⟨MvPolynomial.X j, _⟩
    exact Localization.mk_eq_mk_iff.2 (Localization.r_of_eq (by simp))
  change (localizationDualPartial y.1 k _).snd = _
  rw [hval]
  erw [localizationDualPartial_mk_snd]
  rw [MvPolynomial.pderiv_X, MvPolynomial.pderiv_X]
  by_cases hki : k = i <;> by_cases hkj : k = j
  · subst hki; subst hkj
    simp only [↓reduceIte, Pi.single_eq_same, mul_one, sub_self, Localization.mk_zero,
      Localization.mk_mul, one_mul, sub_mul]
    symm
    rw [sub_eq_zero]
    apply Localization.mk_eq_mk_iff.2 (Localization.r_of_eq (by
      change (MvPolynomial.X k * MvPolynomial.X k) * 1 = MvPolynomial.X k * MvPolynomial.X k
      ring))
  · subst hki
    have hji : j ≠ k := fun h => hkj h.symm
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hji]
    simp only [↓reduceIte, hkj, mul_one, mul_zero, sub_zero, one_mul]
    apply Localization.mk_eq_mk_iff.2 (Localization.r_of_eq (by
      change MvPolynomial.X j * MvPolynomial.X j = (MvPolynomial.X j * MvPolynomial.X j) * 1
      ring))
  · subst hkj
    have hik : i ≠ k := fun h => hki h.symm
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hik]
    simp only [↓reduceIte, hki, mul_one, mul_zero, zero_sub, Localization.mk_mul, Localization.neg_mk]
  · have hki' : i ≠ k := fun h => hki h.symm
    have hkj' : j ≠ k := fun h => hkj h.symm
    rw [Pi.single_eq_of_ne hki', Pi.single_eq_of_ne hkj']
    simp only [hki, hkj, ↓reduceIte, mul_zero, sub_self, zero_mul, Localization.mk_zero]

end
