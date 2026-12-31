module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild2
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.betti_deRham_complexification_bijective

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.ComplexPoint AlgebraicTopology.Singular
open scoped DirectSum TensorProduct

namespace HodgeAtoms.TwistInvariance

/-- The total comparison is, by construction, the direct sum over degrees `k` of the scalar
extensions of the degree-`k` comparisons `fieldToDeRhamCohomologyLinear ℚ X k ∘ e_k⁻¹`
(with `e_k = rationalCohomologyLinearEquivSingularCohomology X k`), precomposed with the
distribution of `ℂ ⊗[ℚ] -` over the direct sum. -/
theorem totalBettiToDeRham_eq (X : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] :
    totalBettiToDeRham X =
      letI : ∀ U : Opens (ComplexPoint X), ParacompactSpace U :=
        fun U => openParacompactSpace X U
      (DirectSum.lmap fun k =>
        ((fieldToDeRhamCohomologyLinear ℚ X k).comp
          (rationalCohomologyLinearEquivSingularCohomology X k).symm.toLinearMap).liftBaseChange
            ℂ).comp
        (TensorProduct.directSumRight ℚ ℂ ℂ
          (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint X)) k : Type))).toLinearMap := by
  rfl

/-- On a pure tensor `c ⊗ x` with `x` of degree `k`, the total comparison is `c` times the
degree-`k` comparison of `x`, placed in degree `k`. -/
theorem totalBettiToDeRham_tmul_lof (X : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] (k : ℕ) (c : ℂ)
    (x : (Cohomology ℚ (TopCat.of (ComplexPoint X)) k : Type)) :
    totalBettiToDeRham X (c ⊗ₜ[ℚ] DirectSum.lof ℚ ℕ
        (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint X)) k : Type)) k x) =
      DirectSum.lof ℂ ℕ (fun k => DeRhamHypercohomology X (k : ℤ)) k
        (c • fieldToDeRhamCohomologyLinear ℚ X k
          (letI : ∀ U : Opens (ComplexPoint X), ParacompactSpace U :=
            fun U => openParacompactSpace X U
           (rationalCohomologyLinearEquivSingularCohomology X k).symm x)) := by
  simp only [totalBettiToDeRham, LinearMap.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.directSumRight_tmul_lof, DirectSum.lmap_lof, LinearMap.liftBaseChange_tmul]

/-- In degree `k` the total comparison restricted to `ℂ ⊗[ℚ] Hᵏ` is the scalar extension of the
degree-`k` comparison, placed in degree `k`. -/
theorem totalBettiToDeRham_comp_lof (X : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] (k : ℕ) :
    (totalBettiToDeRham X).comp ((DirectSum.lof ℚ ℕ
        (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint X)) k : Type)) k).baseChange ℂ) =
      letI : ∀ U : Opens (ComplexPoint X), ParacompactSpace U :=
        fun U => openParacompactSpace X U
      (DirectSum.lof ℂ ℕ (fun k => DeRhamHypercohomology X (k : ℤ)) k).comp
        (((fieldToDeRhamCohomologyLinear ℚ X k).comp
          (rationalCohomologyLinearEquivSingularCohomology X k).symm.toLinearMap).liftBaseChange
            ℂ) := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro c t
  simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul, totalBettiToDeRham_tmul_lof,
    LinearMap.liftBaseChange_tmul, LinearEquiv.coe_coe]

/-- The total comparison carries the complexified Betti summand of degree `n` onto
the de Rham summand of the same degree. -/
@[blueprint "total_betti_derham_degree_range"]
theorem totalBettiToDeRham_degree_range (X : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] (n : ℕ) :
    LinearMap.range ((totalBettiToDeRham X).comp
      ((DirectSum.lof ℚ ℕ (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint X)) k : Type))
        n).baseChange ℂ)) =
      LinearMap.range (DirectSum.lof ℂ ℕ (fun k => DeRhamHypercohomology X (k : ℤ)) n) := by
  let S : ℕ → Type := fun k => (Cohomology ℚ (TopCat.of (ComplexPoint X)) k : Type)
  let E : ℕ → Type 1 := fun k => DeRhamHypercohomology X (k : ℤ)
  let : ∀ U : Opens (ComplexPoint X), ParacompactSpace U := fun U => openParacompactSpace X U
  let f : (ℂ ⊗[ℚ] S n) →ₗ[ℂ] E n :=
    ((fieldToDeRhamCohomologyLinear ℚ X n).comp
      (rationalCohomologyLinearEquivSingularCohomology X n).symm.toLinearMap).liftBaseChange ℂ
  have hcomp : (totalBettiToDeRham X).comp ((DirectSum.lof ℚ ℕ S n).baseChange ℂ) =
      (DirectSum.lof ℂ ℕ E n).comp f := by
    exact totalBettiToDeRham_comp_lof X n
  have hf : Function.Surjective f := by
    have h : f = ((fieldToDeRhamCohomologyLinear ℚ X n).liftBaseChange ℂ).comp
        ((rationalCohomologyLinearEquivSingularCohomology X n).symm.baseChange ℚ ℂ _ _).toLinearMap := by
      apply TensorProduct.AlgebraTensorModule.ext
      intro c t
      simp [f]
    rw [h, LinearMap.coe_comp]
    exact (betti_deRham_complexification_bijective X n).2.comp (LinearEquiv.surjective _)
  rw [hcomp, LinearMap.range_comp, LinearMap.range_eq_top.mpr hf, Submodule.map_top]

end HodgeAtoms.TwistInvariance
