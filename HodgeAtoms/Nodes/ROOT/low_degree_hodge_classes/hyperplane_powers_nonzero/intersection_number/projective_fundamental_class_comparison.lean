module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_integral.projective_complex_fundamental_class
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.oriented_fundamental_class_normalization.general_chain_coefficient_change
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_fundamental_class_comparison.local_images
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_fundamental_class_comparison.coefficient_compatibility
public import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.chartLocalClass

@[expose] public section

open AlgebraicGeometry AlgebraicTopology AlgebraicTopology.Singular CategoryTheory
open scoped ContDiff Manifold

attribute [local instance] ULift.algebra'
attribute [local instance 2000] ModuleCat.Algebra.instLinear

namespace HodgeAtoms

/-- On `ℙ⁵(ℂ)`, the integral class whose image in local homology at every point is the chart
generator of the complex orientation exists, and its rational image is MINUS the image of
`projectiveComplexFundamentalClass 5` (Tau Ceti's class, whose local images are minus the chart
generators in odd complex dimension) under the identification of the projectivization of `ℂ⁶`
with the complex points of `ℙ⁵` and the change of coefficients to `ℚ`. -/
@[blueprint "ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_fundamental_class_comparison"]
theorem projectiveFundamentalClassComparison :
    let P5 : Over (Spec ↧ℂ) :=
      Over.mk (ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ)))
    letI : SmoothOfRelativeDimension 5 P5.hom :=
      projective_space_smooth_relative_dimension 5
    let X : Type := ComplexPoint P5
    let T : TopCat := TopCat.of X
    let R : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ
    let Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)
    let res : ModuleCat.{0} ℚ ⥤ ModuleCat.{0} ℤ :=
      ModuleCat.restrictScalars.{0} (Int.castRingHom ℚ)
    let coeff : Z ⟶ res.obj R :=
      ModuleCat.ofHom
        ((Int.castRingHom ℚ).toAddMonoidHom.toIntLinearMap.comp
          ULift.moduleEquiv.toLinearMap)
    let pToCP : TopCat.of (Projectivization ℂ (Fin 6 → ℂ)) ⟶ T :=
      TopCat.ofHom
        ⟨ComplexProjectiveSpace.projectivizationToComplexPoint (n := 5),
          ComplexProjectiveSpace.continuous_projectivizationToComplexPoint (n := 5)⟩
    let fundInt : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * 5)).obj Z).obj T :=
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * 5)).obj Z).map pToCP).hom
        (projectiveComplexFundamentalClass 5)
    let fundRat : ((singularHomologyFunctor (ModuleCat.{0} ℚ) (2 * 5)).obj R).obj T :=
      ((Functor.singularHomologyFunctorObjCompIso res R (2 * 5)).inv.app T).hom
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * 5)).map coeff).app T |>.hom fundInt)
    ∃ cP : Homology ℤ T (2 * 5),
      (∀ (x : X) (φ : OpenPartialHomeomorph X (Fin 5 → ℂ)),
        φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin 5 → ℂ) ω X → ∀ hx : x ∈ φ.source,
          (relativeHomologyProjection ℤ (pointComplementPair x) (2 * 5)).hom cP =
            chartLocalClass 5 φ x hx) ∧
      (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 T (2 * 5) cP = -fundRat := by
  intro P5 X T R Z res coeff pToCP fundInt fundRat
  refine ⟨-(TauCeti.uliftIntHomologyIso T (2 * 5)).hom fundInt, fun x φ hφ hx => ?_, ?_⟩
  · erw [LinearMap.map_neg, projectiveFundamentalClassComparisonLocalImages x φ hφ hx, neg_neg]
  · erw [map_neg, projectiveFundamentalClassComparisonCoefficientCompatibility]

end HodgeAtoms
