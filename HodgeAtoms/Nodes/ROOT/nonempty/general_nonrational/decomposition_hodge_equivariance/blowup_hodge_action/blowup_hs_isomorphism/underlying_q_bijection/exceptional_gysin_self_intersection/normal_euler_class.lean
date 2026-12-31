module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.ComplexOrientedGysinPushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.cartier_divisor_restricted_bundle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
public import Hironaka.Scheme.Smooth.BlowUpSmooth
public import Hironaka.Scheme.Smooth.ExceptionalDivisor
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Homological
public import Other.AlgebraicGeometry.ComplexPoint.Basic
public import Other.AlgebraicTopology.Singular.CohomologyZero
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.chartLocalClass
public import Mathlib.Analysis.CStarAlgebra.Classes
public import TauCeti.Algebra.Category.ModuleCat.Algebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.cartier_divisor_restricted_bundle.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.normal_euler_class.divisor_gysin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.normal_euler_class.gysin_orientation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.normal_euler_class.rational_gysin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_pullback

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicTopology
open AlgebraicTopology.Singular
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- The normal class of a smooth effective Cartier divisor is `-c₁((j^* O_B(D))^∨)`.

For every smooth complex variety `B` of relative dimension `n ≥ 1` whose structure map
to `Spec C` is projective, and every
smooth effective Cartier divisor `j : D → B` (`D` the subscheme of an effective Cartier
ideal sheaf `E` on `B`, `D` smooth of dimension `n-1` over `ℂ`), let
`L = (j^* O_B(D))^∨` be `cartierDivisorRestrictedBundle E hCart` and `q = c₁(L) ∈ H²(D; ℚ)`
via the algebraic first Chern class and the rational coefficient map. For every
real-manifold structure and Tau Ceti homological orientation of `D(ℂ)` and `B(ℂ)` whose
fundamental classes realize the canonical complex orientations `chartLocalClass`, the
restriction to `D` of the oriented Gysin image of the constant class
`1 ∈ H⁰(D; ℚ)` (`AlgebraicTopology.Singular.cohomologyUnitZero`) is `-q`:
`j^*(j_*(1)) = -q` in `H²(D; ℚ)`.

The exceptional Cartier divisor of a smooth blow-up is the special case the parent node
uses. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.normal_euler_class"]
theorem cartier_divisor_gysin_normal_euler_class
    {B : Scheme.{0}} (fB : B ⟶ Spec (CommRingCat.of ℂ)) (n : ℕ)
    (hBproj : IsProjective fB)
    [SmoothOfRelativeDimension n fB]
    (E : B.IdealSheafData) (hCart : E.IsEffectiveCartier)
    [SmoothOfRelativeDimension (n - 1) (E.subschemeι ≫ fB)]
    (hn : 1 ≤ n) :
    let YB : Over (Spec (CommRingCat.of ℂ)) := Over.mk fB
    let YD : Over (Spec (CommRingCat.of ℂ)) := Over.mk (E.subschemeι ≫ fB)
    let jOver : YD ⟶ YB :=
      Over.homMk E.subschemeι (by dsimp [YB, YD])
    letI : IsProjective YB.hom := hBproj
    letI : SmoothOfRelativeDimension n YB.hom :=
      inferInstanceAs (SmoothOfRelativeDimension n fB)
    letI : SmoothOfRelativeDimension (n - 1) YD.hom :=
      inferInstanceAs (SmoothOfRelativeDimension (n - 1) (E.subschemeι ≫ fB))
    letI : IsClosedImmersion jOver.left := by
      change IsClosedImmersion E.subschemeι
      infer_instance
    letI : T2Space (ComplexPoint YB) := IsProjective.complexPoint_t2Space (X := YB)
    letI : CompactSpace (ComplexPoint YB) := IsProjective.complexPoint_compactSpace (X := YB)
    let hjClosed : Topology.IsClosedEmbedding (Point.continuousMap jOver) :=
      ComplexPoint.isClosedEmbedding_map_of_closedImmersion jOver
    letI : T2Space (ComplexPoint YD) := hjClosed.isEmbedding.t2Space
    letI : CompactSpace (ComplexPoint YD) := hjClosed.compactSpace
    letI : SecondCountableTopology (ComplexPoint YB) :=
      generalAnalyticLineBundle_finite_type_second_countable YB
    letI : SecondCountableTopology (ComplexPoint YD) :=
      hjClosed.isEmbedding.secondCountableTopology
    let TD : TopCat.{0} := complexAnalytification.obj YD
    let TB : TopCat.{0} := complexAnalytification.obj YB
    let jTop : TD ⟶ TB := complexAnalytification.map jOver
    let q : Cohomology ℚ TD 2 :=
      (integralToRationalCohomology TD 2)
        (algebraicLineBundleFirstChernClass YD (n - 1) (cartierDivisorRestrictedBundle E hCart))
    let nD : ℕ := 2 * (n - 1)
    let nB : ℕ := 2 * n
    ∀ (chartD : ChartedSpace (Fin nD → ℝ) (ComplexPoint YD))
      (oD : @TauCeti.HomologicalOrientation (ComplexPoint YD) (Fin nD → ℝ)
        inferInstance inferInstance inferInstance inferInstance inferInstance chartD nD)
      (hoD : letI := chartD
        ∀ (y : ComplexPoint YD)
          (φ : OpenPartialHomeomorph (ComplexPoint YD) (Fin (n - 1) → ℂ)),
          φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin (n - 1) → ℂ) ω (ComplexPoint YD) →
          ∀ hy : y ∈ φ.source,
            (relativeHomologyProjection ℤ (pointComplementPair y) nD).hom
              ((TauCeti.uliftIntHomologyIso TD nD).hom
                (oD.fundamentalClass (Module.finrank_fin_fun ℝ))) =
              chartLocalClass (n - 1) φ y hy)
      (chartB : ChartedSpace (Fin nB → ℝ) (ComplexPoint YB))
      (oB : @TauCeti.HomologicalOrientation (ComplexPoint YB) (Fin nB → ℝ)
        inferInstance inferInstance inferInstance inferInstance inferInstance chartB nB)
      (hoB : letI := chartB
        ∀ (y : ComplexPoint YB)
          (φ : OpenPartialHomeomorph (ComplexPoint YB) (Fin n → ℂ)),
          φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin n → ℂ) ω (ComplexPoint YB) →
          ∀ hy : y ∈ φ.source,
            (relativeHomologyProjection ℤ (pointComplementPair y) nB).hom
              ((TauCeti.uliftIntHomologyIso TB nB).hom
                (oB.fundamentalClass (Module.finrank_fin_fun ℝ))) =
              chartLocalClass n φ y hy),
      letI : ChartedSpace (Fin nD → ℝ) (ComplexPoint YD) := chartD
      letI : ChartedSpace (Fin nB → ℝ) (ComplexPoint YB) := chartB
      cohomologyMap ℚ 2 jTop
          (complexOrientedGysinPushforwardNat ℚ nD nB (ComplexPoint YD) (ComplexPoint YB)
            oD oB jTop 0 2 (by dsimp [nD, nB]; omega)
            (AlgebraicTopology.Singular.cohomologyUnitZero ℚ TD)) = -q := by
  have hc : n = n - 1 + 1 := by omega
  intro YB YD jOver hjClosed TD TB jTop q nD nB chartD oD hoD chartB oB hoB
  have _ : IsProjective YB.hom := hBproj
  have _ : SmoothOfRelativeDimension n YB.hom := inferInstanceAs (SmoothOfRelativeDimension n fB)
  have _ : SmoothOfRelativeDimension (n - 1) YD.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (n - 1) (E.subschemeι ≫ fB))
  have _ : T2Space (ComplexPoint YB) := IsProjective.complexPoint_t2Space (X := YB)
  have _ : CompactSpace (ComplexPoint YB) := IsProjective.complexPoint_compactSpace (X := YB)
  have _ : T2Space (ComplexPoint YD) := hjClosed.isEmbedding.t2Space
  have _ : CompactSpace (ComplexPoint YD) := hjClosed.compactSpace
  have _ : SecondCountableTopology (ComplexPoint YB) :=
    generalAnalyticLineBundle_finite_type_second_countable YB
  have _ : SecondCountableTopology (ComplexPoint YD) :=
    hjClosed.isEmbedding.secondCountableTopology
  have _ : SmoothOfRelativeDimension (n - 1) (Over.mk (E.subschemeι ≫ YB.hom)).hom :=
    inferInstanceAs (SmoothOfRelativeDimension (n - 1) YD.hom)
  have _ : T2Space (ComplexPoint (Over.mk (E.subschemeι ≫ YB.hom))) :=
    inferInstanceAs (T2Space (ComplexPoint YD))
  have _ : CompactSpace (ComplexPoint (Over.mk (E.subschemeι ≫ YB.hom))) :=
    inferInstanceAs (CompactSpace (ComplexPoint YD))
  let M := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback jOver.left).obj
    hCart.toInvertibleSheaf.dual
  have hgys : @complexOrientedGysinPushforwardNat ℚ _ nD nB (ComplexPoint YD) (ComplexPoint YB)
      _ _ chartD _ _ _ chartB _ oD oB jTop 0 2 (by dsimp [nD, nB]; omega)
        (cohomologyUnitZero ℚ TD) =
      integralToRationalCohomology TB 2
        (algebraicLineBundleFirstChernClass YB n hCart.toInvertibleSheaf.dual) :=
    (complexOrientedGysinPushforwardNat_congr_fundamentalClass ℚ (2 * (n - 1)) (2 * n)
      (ComplexPoint YD) (ComplexPoint YB) jTop chartD
      (complexChartTauOrientation (n - 1) (ComplexPoint YD)).choose chartB
      (complexChartTauOrientation n (ComplexPoint YB)).choose oD
      (complexChartTauOrientation (n - 1) (ComplexPoint YD)).choose_spec.choose oB
      (complexChartTauOrientation n (ComplexPoint YB)).choose_spec.choose
      (coefficientFundamentalClass_eq_of_chartLocalClass ℚ (n - 1) (ComplexPoint YD) chartD _ oD _
        hoD (complexChartTauOrientation (n - 1) (ComplexPoint YD)).choose_spec.choose_spec)
      (coefficientFundamentalClass_eq_of_chartLocalClass ℚ n (ComplexPoint YB) chartB _ oB _
        hoB (complexChartTauOrientation n (ComplexPoint YB)).choose_spec.choose_spec)
      0 2 (by omega) (Nat.zero_le _) _).trans
      (divisor_gysin_unit_eq_firstChernClass YB (n - 1) n hc E hCart)
  have hpull : cohomologyMap ℤ 2 jTop
      (algebraicLineBundleFirstChernClass YB n hCart.toInvertibleSheaf.dual) =
        algebraicLineBundleFirstChernClass YD (n - 1) M :=
    algebraicLineBundleFirstChernClass_pullback YD YB (n - 1) n jOver _
  have hdual : algebraicLineBundleFirstChernClass YD (n - 1)
      (cartierDivisorRestrictedBundle E hCart) =
      -algebraicLineBundleFirstChernClass YD (n - 1) M :=
    (congrArg (algebraicLineBundleFirstChernClass YD (n - 1))
      (cartierDivisorRestrictedBundle_def E hCart)).trans
      (algebraicLineBundleFirstChernClass_dual YD (n - 1) M)
  have hq : -q = integralToRationalCohomology TD 2
      (algebraicLineBundleFirstChernClass YD (n - 1) M) := by
    refine (congrArg (fun a ↦ -integralToRationalCohomology TD 2 a) hdual).trans ?_
    exact (congrArg Neg.neg (map_neg (integralToRationalCohomology TD 2) _)).trans (neg_neg _)
  refine (congrArg (cohomologyMap ℚ 2 jTop) hgys).trans ?_
  refine (cohomologyMap_integralToRationalCohomology jTop 2 _).trans ?_
  exact (congrArg (integralToRationalCohomology TD 2) hpull).trans hq.symm

end HodgeAtoms
