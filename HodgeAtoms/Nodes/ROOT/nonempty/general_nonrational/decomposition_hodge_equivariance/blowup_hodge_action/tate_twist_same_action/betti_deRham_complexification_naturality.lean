module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Module.LinearMap.Rat
public import Other.AlgebraicGeometry.Hodge.Filtration
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.betti_constant_sheaf_complexification_equiv

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ComplexPoint
open scoped TensorProduct

namespace HodgeAtoms.TwistInvariance

/-- The scalar extension of the rational comparison agrees with the complex comparison after
identifying the scalar-extended constant-sheaf cohomology with its complex-coefficient version. -/
@[blueprint "betti_deRham_complexification_naturality"]
theorem betti_deRham_complexification_naturality
    (X : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] (n : ℕ) :
    letI : Module ℚ (H^n(X; ℂ)) := Module.compHom _ (algebraMap ℚ ℂ)
    let g : H^n(X; ℚ) →+ H^n(X; ℂ) :=
      (hypercohomologyAddEquivConstantCohomology ℂ X n).toAddMonoidHom.comp
        (fieldToComplexCohomology ℚ X n)
    let j : H^n(X; ℚ) →ₗ[ℚ] H^n(X; ℂ) := g.toRatLinearMap
    (fieldToDeRhamCohomologyLinear ℚ X n).liftBaseChange ℂ =
      (fieldToDeRhamCohomologyLinear ℂ X n).comp
        (LinearEquiv.ofBijective (j.liftBaseChange ℂ)
          (betti_constant_sheaf_complexification_equiv X n)).toLinearMap := by
  dsimp only
  have hunit : fieldToComplexConstantSheafComplexInt ℂ X = 𝟙 _ := by
    have h : fieldToComplexConstantSheaf ℂ X = 𝟙 _ := by
      have hmap :
          AddCommGrpCat.ofHom (algebraMap ℂ ℂ).toAddMonoidHom =
            𝟙 (AddCommGrpCat.of ℂ) := by
        ext z
        rfl
      change (TopCat.Sheaf.constantFunctor ↧(ComplexPoint X)).map _ = _
      rw [hmap]
      exact (TopCat.Sheaf.constantFunctor ↧(ComplexPoint X)).map_id _
    unfold fieldToComplexConstantSheafComplexInt
    rw [h, (CochainComplex.single₀ (AnalyticAdditiveSheaf X)).map_id]
    exact HomologicalComplex.extendMap_id _ _
  have hcomplex (y : ComplexConstantCohomology X n) :
      fieldToComplexCohomology ℂ X n
          (hypercohomologyAddEquivConstantCohomology ℂ X n y) = y := by
    unfold fieldToComplexCohomology
    simp only [AddMonoidHom.comp_apply, AddEquiv.toAddMonoidHom_eq_coe,
      AddMonoidHom.coe_ofClass]
    rw [hunit, hypercohomologyMap_id]
    exact AddEquiv.apply_symm_apply _ y
  have hcomparison (y : ComplexConstantCohomology X n) :
      fieldToDeRhamCohomology ℂ X n
          (hypercohomologyAddEquivConstantCohomology ℂ X n y) =
        hypercohomologyMap X (constantsToHolomorphicDeRhamComplexInt X) n y := by
    rw [fieldToDeRhamCohomology_factor ℂ X n, hcomplex]
  have hfactor (x : H^n(X; ℚ)) :
      fieldToDeRhamCohomologyLinear ℚ X n x =
        fieldToDeRhamCohomologyLinear ℂ X n
          (hypercohomologyAddEquivConstantCohomology ℂ X n
            (fieldToComplexCohomology ℚ X n x)) := by
    change fieldToDeRhamCohomology ℚ X n x = _
    rw [fieldToDeRhamCohomology_factor ℚ X n]
    exact (hcomparison _).symm
  apply LinearMap.ext
  intro t
  refine TensorProduct.inductionOn t ?_ ?_
  · intro c x
    simp only [LinearMap.comp_apply, LinearMap.liftBaseChange_tmul,
      LinearEquiv.coe_toLinearMap, LinearEquiv.ofBijective_apply,
      LinearMap.map_smul, AddEquiv.toAddMonoidHom_eq_coe]
    change c • fieldToDeRhamCohomologyLinear ℚ X n x =
      c • fieldToDeRhamCohomologyLinear ℂ X n
        (hypercohomologyAddEquivConstantCohomology ℂ X n
          (fieldToComplexCohomology ℚ X n x))
    exact congrArg (fun y => c • y) (hfactor x)
  · intro a b ha hb
    simp [ha, hb]

end HodgeAtoms.TwistInvariance

end
