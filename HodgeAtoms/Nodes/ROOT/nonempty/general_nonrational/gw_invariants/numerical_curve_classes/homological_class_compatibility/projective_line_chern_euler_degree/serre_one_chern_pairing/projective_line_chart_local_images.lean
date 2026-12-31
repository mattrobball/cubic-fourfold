module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_integral.projective_complex_fundamental_class
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.serre_one_chern_pairing.projective_line_chart_local_images_chart_one
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.chartLocalClass

@[expose] public section

open AlgebraicGeometry AlgebraicTopology AlgebraicTopology.Singular CategoryTheory
open scoped ContDiff Manifold

namespace HodgeAtoms

/-- The negative of the transported Tau Ceti fundamental class has the positive complex local class
in every holomorphic chart of the analytic complex points of the projective line. -/
@[blueprint "projective_line_chart_local_images"]
theorem projectiveLineChartLocalImages :
    let Y : Over (Spec ↧ℂ) :=
      Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec ↧ℂ))
    letI : SmoothOfRelativeDimension 1 Y.hom :=
      projective_space_smooth_relative_dimension 1
    let M := ComplexPoint Y
    let T := TopCat.of M
    let Z := ModuleCat.of ℤ (ULift.{0} ℤ)
    let p : TopCat.of (Projectivization ℂ (Fin 2 → ℂ)) ⟶ T :=
      TopCat.ofHom ⟨ComplexProjectiveSpace.projectivizationToComplexPoint (n := 1),
        ComplexProjectiveSpace.continuous_projectivizationToComplexPoint (n := 1)⟩
    let c := (TauCeti.uliftIntHomologyIso T 2).hom
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj Z).map p).hom
        (projectiveComplexFundamentalClass 1))
    ∀ (x : M) (φ : OpenPartialHomeomorph M (Fin 1 → ℂ)),
      φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin 1 → ℂ) ω M → ∀ hx : x ∈ φ.source,
        (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom (-c) =
            chartLocalClass 1 φ x hx := by
  intro Y M T Z p c x φ hφ hx
  obtain ⟨y, rfl⟩ :=
    ComplexProjectiveSpace.surjective_projectivizationToComplexPoint (n := 1) x
  induction y using Projectivization.ind with
  | h v hv =>
      by_cases h0 : v 0 ≠ 0
      · exact projectiveLineChartLocalImagesChartOne 0 v hv h0 φ hφ hx
      · have h0' : v 0 = 0 := by
          by_contra h
          exact h0 h
        have h1 : v 1 ≠ 0 := by
          intro h1
          apply hv
          funext i
          fin_cases i
          · exact h0'
          · exact h1
        exact projectiveLineChartLocalImagesChartOne 1 v hv h1 φ hφ hx

end HodgeAtoms
