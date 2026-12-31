module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient.ambient_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_fundamental_class_comparison
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_fundamental_class_comparison.coefficient_compatibility
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_integral.projective_chart_fundamental_class
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_integral.projective_chart_fundamental_class.api
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_integral.projective_complex_fundamental_class
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pic_hyperplane.projective_space_picard_public.projectiveSpaceTwistInvertible
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_core_is_holomorphic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.chartLocalClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.oriented_fundamental_class_normalization.general_chain_coefficient_change
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.line_bundle_pullback.standard_cocycle.projective_space_is_projective_variety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.integral_complex_fundamental_class
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass

public section

open AlgebraicGeometry AlgebraicTopology AlgebraicTopology.Singular CategoryTheory MonoidalCategory
open scoped ContDiff Manifold

attribute [local instance] MvPolynomial.gradedAlgebra ULift.algebra'
attribute [local instance 2000] ModuleCat.Algebra.instLinear
attribute [local instance] MonoidalPreadditive.monoidalLinearInt

namespace HodgeAtoms

/-- On `ℙ⁵(ℂ)`, against the chart-normalized fundamental class (local images the chart local
classes, that is, the standard complex orientation), the fifth power of the exponential-sequence
first Chern class `h` of `O(1)` integrates to `1`, and `(3h) ∪ h⁴` integrates to `3`. -/
@[blueprint "ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree_chart_class"]
theorem projectiveSpaceDegreeChartClass :
    let A : ℕ → Submodule ℂ (MvPolynomial (Fin 6) ℂ) :=
      MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
    let P5 : Over (Spec ↧ℂ) :=
      Over.mk (ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ)))
    let e : Proj A ≅ P5.left := Classical.choose cubicAmbientProjectiveSpaceComparison
    let F1 : (Proj A).Modules := Proj.twistingSheaf A 1
    letI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (Proj A) F1 :=
      projectiveSpaceTwistInvertible 1
    let O1 : TauCeti.AlgebraicGeometry.InvertibleSheaf P5.left :=
      ⟨(Scheme.Modules.pullback e.inv).obj F1, inferInstance⟩
    let L := generalAnalyticLineBundle P5 O1
    letI : SmoothOfRelativeDimension 5 P5.hom :=
      projective_space_smooth_relative_dimension 5
    let X : Type := ComplexPoint P5
    let T : TopCat := TopCat.of X
    letI : SecondCountableTopology X :=
      ChartedSpace.secondCountable_of_sigmaCompact (Fin 5 → ℂ) X
    letI : L.IsContMDiff 𝓘(ℂ, Fin 5 → ℂ) ω :=
      (algebraicLineBundleCore_isHolomorphic P5 O1).1 5
    let R : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ
    let H (k : ℕ) := T.singularCohomology R ℚ R k
    let h : H 2 :=
      (integralCoefficientMap T 2).hom
        ((cochainModelComparison ℤ T 2).hom
          (sheafSingularComparisonWithChernClass 5 X L.Fiber).2)
    let cup (p : ℕ) (a : H p) (b : H 2) : H (p + 2) :=
      T.singularCup ℚ (λ_ R).inv (λ_ R).hom p 2 (p + 2) rfl a b
    ∀ cP : Homology ℤ T (2 * 5),
      (∀ (x : X) (φ : OpenPartialHomeomorph X (Fin 5 → ℂ)),
        φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin 5 → ℂ) ω X → ∀ hx : x ∈ φ.source,
          (relativeHomologyProjection ℤ (pointComplementPair x) (2 * 5)).hom cP =
            chartLocalClass 5 φ x hx) →
      let integral (c : H (2 * 5)) : ℚ :=
        (T.singularKronecker ℚ (2 * 5) c).hom
          ((generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 T (2 * 5) cP)
      integral (cup 8 (cup 6 (cup 4 (cup 2 h h) h) h) h) = 1 ∧
        integral (cup 8 (cup 6 (cup 4 (cup 2 ((3 : ℚ) • h) h) h) h) h) = 3 := by
  intro A P5 e F1 O1 L X T R H h cup cP hcP integral
  -- Named coefficient data, matching projective_space_degree / the comparison.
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
  let fundIntComplex :
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * 5)).obj Z).obj T :=
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * 5)).obj Z).map pToCP).hom
      (projectiveComplexFundamentalClass 5)
  let fundIntChart :
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * 5)).obj Z).obj T :=
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * 5)).obj Z).map pToCP).hom
      (projectiveChartFundamentalClass 5)
  let fundRatComplex :
      ((singularHomologyFunctor (ModuleCat.{0} ℚ) (2 * 5)).obj R).obj T :=
    ((Functor.singularHomologyFunctorObjCompIso res R (2 * 5)).inv.app T).hom
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * 5)).map coeff).app T |>.hom
        fundIntComplex)
  let fundRatChart :
      ((singularHomologyFunctor (ModuleCat.{0} ℚ) (2 * 5)).obj R).obj T :=
    ((Functor.singularHomologyFunctorObjCompIso res R (2 * 5)).inv.app T).hom
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * 5)).map coeff).app T |>.hom
        fundIntChart)
  -- Chart fund class = (-1)^5 • complex fund class, so fundRatChart = -fundRatComplex.
  have hChartInt : fundIntChart = -fundIntComplex := by
    dsimp only [fundIntChart, fundIntComplex]
    rw [projectiveChartFundamentalClass_def]
    have hsign : ((-1 : ℤ) ^ (5 : ℕ)) = (-1 : ℤ) := by norm_num
    rw [hsign, neg_one_zsmul]
    exact map_neg _ _
  have hChartRat : fundRatChart = -fundRatComplex := by
    dsimp only [fundRatChart, fundRatComplex]
    rw [hChartInt, map_neg, map_neg]
    rfl
  -- Comparison: there is a chart-normalized class with rational image -fundRatComplex.
  obtain ⟨cP0, hcP0, hrat⟩ := projectiveFundamentalClassComparison
  -- Uniqueness of chart-normalized classes: the uniqueness part of
  -- `integral_complex_fundamental_class` at N = 5, Y = P5. P5 is projective and integral
  -- (hence connected) by `projectiveSpace_is_projective_variety 5`.
  haveI : SmoothOfRelativeDimension 5 P5.hom :=
    projective_space_smooth_relative_dimension 5
  haveI : IsProjective P5.hom :=
    (projectiveSpace_is_projective_variety 5).2
  haveI : AlgebraicGeometry.IsIntegral P5.left :=
    (projectiveSpace_is_projective_variety 5).1
  have hcP_eq : cP = cP0 :=
    (integral_complex_fundamental_class 5 P5).unique hcP hcP0
  -- Rational image of cP is fundRatChart.
  have hrat' :
      (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 T (2 * 5) cP =
        fundRatChart := by
    rw [hcP_eq, hrat, hChartRat]
  -- Degree against fundRatChart.
  have hdeg := projective_space_degree
  have hFirst : integral (cup 8 (cup 6 (cup 4 (cup 2 h h) h) h) h) = 1 := by
    simp only [integral]
    rw [hrat']
    -- hdeg.1 is the same Kronecker evaluation against fundRatChart.
    exact hdeg.1
  refine ⟨hFirst, ?_⟩
  have hLin : integral (cup 8 (cup 6 (cup 4 (cup 2 ((3 : ℚ) • h) h) h) h) h) =
      (3 : ℚ) * integral (cup 8 (cup 6 (cup 4 (cup 2 h h) h) h) h) := by
    simp only [integral, cup, map_smul, LinearMap.smul_apply, ModuleCat.hom_smul, smul_eq_mul]
  rw [hLin, hFirst, mul_one]

end HodgeAtoms
