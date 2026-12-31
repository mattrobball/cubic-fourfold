module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_integral.projective_complex_fundamental_class
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_fundamental_class_comparison.local_images_source
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_fundamental_class_comparison.local_images_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.chartLocalClass

@[expose] public section

open AlgebraicGeometry AlgebraicTopology AlgebraicTopology.Singular CategoryTheory
open scoped ContDiff Manifold

attribute [local instance] ULift.algebra'
attribute [local instance 2000] ModuleCat.Algebra.instLinear

namespace HodgeAtoms

/-- Child 1 of the fundamental class comparison: the transported Tau Ceti projective
fundamental class has the NEGATIVES of the chart local classes as local images. -/
@[blueprint "ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_fundamental_class_comparison.local_images"]
theorem projectiveFundamentalClassComparisonLocalImages :
    let P5 : Over (Spec ↧ℂ) :=
      Over.mk (ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ)))
    letI : SmoothOfRelativeDimension 5 P5.hom :=
      projective_space_smooth_relative_dimension 5
    let X : Type := ComplexPoint P5
    let T : TopCat := TopCat.of X
    let Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)
    let pToCP : TopCat.of (Projectivization ℂ (Fin 6 → ℂ)) ⟶ T :=
      TopCat.ofHom
        ⟨ComplexProjectiveSpace.projectivizationToComplexPoint (n := 5),
          ComplexProjectiveSpace.continuous_projectivizationToComplexPoint (n := 5)⟩
    let fundInt : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * 5)).obj Z).obj T :=
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * 5)).obj Z).map pToCP).hom
        (projectiveComplexFundamentalClass 5)
    let c0 : Homology ℤ T (2 * 5) := (TauCeti.uliftIntHomologyIso T (2 * 5)).hom fundInt
    ∀ (x : X) (φ : OpenPartialHomeomorph X (Fin 5 → ℂ)),
      φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin 5 → ℂ) ω X → ∀ hx : x ∈ φ.source,
        (relativeHomologyProjection ℤ (pointComplementPair x) (2 * 5)).hom c0 =
          -chartLocalClass 5 φ x hx := by
  intro P5 X T Z pToCP fundInt c0 x φ hφ hx
  have h := projectiveFundamentalClassComparisonTransport
    (-projectiveComplexFundamentalClass 5)
    (fun y ψ hψ hy => by
      have hs := projectiveFundamentalClassComparisonSourceLocalImages y ψ hψ hy
      rw [← neg_eq_iff_eq_neg] at hs
      rw [← hs]
      erw [LinearMap.map_neg, LinearMap.map_neg])
    x φ hφ hx
  erw [LinearMap.map_neg, LinearMap.map_neg, LinearMap.map_neg] at h
  exact neg_eq_iff_eq_neg.mp h

end HodgeAtoms
