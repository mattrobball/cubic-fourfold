module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.classes
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.SeidelVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numerical_inclusion_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.target.api
import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward.api.properNumericalCurvePushforward_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.integral_to_numerical_curve_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.projective_effective_curve_homology_map.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.borel_comparison.numerical.ordinary
import HodgeAtoms.Nodes.Quantum.NumericalDegreeSeparation
import HodgeAtoms.Nodes.Concepts.torus_postcomp_preserves_fibre_degree.point_homotopy
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.integral_homology_map_iso
import HodgeAtoms.Nodes.«def».iritani.seidel_space.space.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.isReduced_of_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.irreducibleSpace_of_smooth_connectedSpace
import HodgeConjecture.Mathlib.Topology.KrullDimension
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.PointwiseDimension

public noncomputable section

open AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false

/-- The inclusions of the fibres of the Seidel bundle over zero and infinity induce the same map on
effective numerical curve classes. -/
@[blueprint "HodgeAtoms.seidelFibrePushforward_eq"]
theorem seidelFibrePushforward_eq {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [MulAction ℂˣ (ComplexPoint Y.over)] (E : SeidelVariety k Y) (i j : Y.over ⟶ E.variety.over)
    (hi : ∀ y, Point.map i y = E.points (seidelFibreZero k (ComplexPoint Y.over) y))
    (hj : ∀ y, Point.map j y = E.points (seidelFibreInfinity k (ComplexPoint Y.over) y))
    [IsClosedImmersion i.left] [IsClosedImmersion j.left]
    (d : effectiveNumericalCurveClasses Y.structureMap) :
    numericalInclusionPushforward i.left (Over.w i) d =
      numericalInclusionPushforward j.left (Over.w j) d := by
  classical
  obtain ⟨β, hβ⟩ := integralToNumericalCurveClass_surjective Y.over d.1 d.2
  -- The two fibre inclusions are homotopic, hence induce the same map on
  -- degree-two integral singular homology.
  have hhom : IntegralKronecker.integralHomologyMap 2
        (TopCat.ofHom (Point.continuousMap i)) =
      IntegralKronecker.integralHomologyMap 2
        (TopCat.ofHom (Point.continuousMap j)) := by
    have hr : 1 < Module.rank ℝ (Fin 2 → ℂ) := by
      rw [← Module.finrank_eq_rank, Module.finrank_pi_fintype]
      norm_num [Complex.finrank_real_complex]
    have hpc : PathConnectedSpace SeidelVector :=
      isPathConnected_iff_pathConnectedSpace.mp
        (isPathConnected_compl_singleton_of_one_lt_rank hr 0)
    obtain ⟨γ⟩ := PathConnectedSpace.joined seidelZeroVector seidelInfinityVector
    apply integralHomologyMap_eq_of_homotopic
    refine ⟨{ toFun := fun p => E.points (seidelMk k (γ p.1) p.2)
              continuous_toFun :=
                E.points.continuous.comp (continuous_quotient_mk'.comp
                  ((γ.continuous.comp continuous_fst).prodMk continuous_snd))
              map_zero_left := ?_, map_one_left := ?_ }⟩
    · intro y
      change E.points (seidelMk k (γ 0) y) = Point.map i y
      rw [γ.source, hi, seidelFibreZero_apply]
    · intro y
      change E.points (seidelMk k (γ 1) y) = Point.map j y
      rw [γ.target, hj, seidelFibreInfinity_apply]
  have hmap : projectiveEffectiveCurveHomologyMap i β =
      projectiveEffectiveCurveHomologyMap j β := by
    apply Subtype.ext
    rw [projectiveEffectiveCurveHomologyMap_apply,
      projectiveEffectiveCurveHomologyMap_apply, hhom]
  -- Naturality of the integral-to-numerical map under proper pushforward,
  -- proved on oriented projective curve image generators.
  have hnat : ∀ (f : Y.over ⟶ E.variety.over) [IsClosedImmersion f.left],
      properNumericalCurvePushforward f.left (Over.w f)
          (integralToNumericalCurveClass Y.over β) =
        integralToNumericalCurveClass E.variety.over
          (projectiveEffectiveCurveHomologyMap f β) := by
    intro f _
    have key : ∀ x (hx : x ∈ AddSubmonoid.closure
          {v | IsOrientedProjectiveCurveImage Y.over v}),
        properNumericalCurvePushforward f.left (Over.w f)
            (integralToNumericalCurveClass Y.over
              ⟨x, by rw [projectiveEffectiveCurveHomology_def]; exact hx⟩) =
          integralToNumericalCurveClass E.variety.over
            (projectiveEffectiveCurveHomologyMap f
              ⟨x, by rw [projectiveEffectiveCurveHomology_def]; exact hx⟩) := by
      intro x hx
      induction hx using AddSubmonoid.closure_induction with
      | mem x hx =>
        obtain ⟨C, hConnected, hSmooth, hProjective, g, c, hc, rfl⟩ :=
          isOrientedProjectiveCurveImage_iff.mp hx
        haveI : ConnectedSpace C.left := hConnected
        haveI : SmoothOfRelativeDimension 1 C.hom := hSmooth
        haveI : IsProjective C.hom := hProjective
        haveI : AlgebraicGeometry.IsNoetherian C.left :=
          TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType C.hom
        have : AlgebraicGeometry.Smooth C.hom :=
          AlgebraicGeometry.SmoothOfRelativeDimension.smooth (n := 1) C.hom
        have : AlgebraicGeometry.IsReduced C.left := isReduced_of_smooth C.hom
        have : IrreducibleSpace C.left :=
          irreducibleSpace_of_smooth_connectedSpace C.hom
        have : AlgebraicGeometry.IsIntegral C.left :=
          AlgebraicGeometry.isIntegral_of_irreducibleSpace_of_isReduced C.left
        have hcurve : Order.krullDim (C.left : Type) = (1 : WithBot ℕ∞) := by
          simpa using
            AlgebraicGeometry.SmoothOfRelativeDimension.orderKrullDim_eq_complex
              (f := C.hom) (d := 1)
        have hTopEq : topologicalKrullDim C.left = 1 := by
          rw [topologicalKrullDim_eq_krullDim, hcurve]
        have : C.left.IsCurveOver ℂ :=
          AlgebraicGeometry.Scheme.isCurveOver_iff.mpr
            ⟨inferInstanceAs (AlgebraicGeometry.IsIntegral C.left),
              inferInstanceAs (AlgebraicGeometry.IsProper C.hom), hTopEq⟩
        have hval : (projectiveEffectiveCurveHomologyMap f
              ⟨IntegralKronecker.integralHomologyMap 2
                  (TopCat.ofHom (Point.continuousMap g))
                  ((IntegralKronecker.homologyComparison
                    (TopCat.of (ComplexPoint C)) 2).symm c),
                isOrientedProjectiveCurveImage_mem
                  (isOrientedProjectiveCurveImage_mk Y.over C hConnected hSmooth
                    hProjective g c hc)⟩).1 =
            IntegralKronecker.integralHomologyMap 2
              (TopCat.ofHom (Point.continuousMap (g ≫ f)))
              ((IntegralKronecker.homologyComparison
                (TopCat.of (ComplexPoint C)) 2).symm c) := by
          rw [projectiveEffectiveCurveHomologyMap_apply]
          have hcomp : TopCat.ofHom (Point.continuousMap (g ≫ f)) =
              TopCat.ofHom (Point.continuousMap g) ≫
                TopCat.ofHom (Point.continuousMap f) := by
            ext z
            exact congrArg Over.Hom.left (Point.map_comp_apply g f z)
          rw [hcomp, IntegralKronecker.integralHomologyMap_comp]
          rfl
        calc properNumericalCurvePushforward f.left (Over.w f)
              (integralToNumericalCurveClass Y.over
                ⟨IntegralKronecker.integralHomologyMap 2
                    (TopCat.ofHom (Point.continuousMap g))
                    ((IntegralKronecker.homologyComparison
                      (TopCat.of (ComplexPoint C)) 2).symm c),
                  isOrientedProjectiveCurveImage_mem
                    (isOrientedProjectiveCurveImage_mk Y.over C hConnected hSmooth
                      hProjective g c hc)⟩)
            = numericalCurveClassOfMap E.variety.over.hom (g.left ≫ f.left) := by
              rw [integralToNumericalCurveClass_apply_generator Y.over C g c hc,
                properNumericalCurvePushforward_numericalCurveClassOfMap_comp
                  f.left (Over.w f) g.left (Over.w g)]
          _ = integralToNumericalCurveClass E.variety.over
                ⟨IntegralKronecker.integralHomologyMap 2
                    (TopCat.ofHom (Point.continuousMap (g ≫ f)))
                    ((IntegralKronecker.homologyComparison
                      (TopCat.of (ComplexPoint C)) 2).symm c),
                  isOrientedProjectiveCurveImage_mem
                    (isOrientedProjectiveCurveImage_mk E.variety.over C hConnected
                      hSmooth hProjective (g ≫ f) c hc)⟩ := by
              rw [integralToNumericalCurveClass_apply_generator
                E.variety.over C (g ≫ f) c hc, Over.comp_left]
          _ = integralToNumericalCurveClass E.variety.over
                (projectiveEffectiveCurveHomologyMap f
                  ⟨IntegralKronecker.integralHomologyMap 2
                      (TopCat.ofHom (Point.continuousMap g))
                      ((IntegralKronecker.homologyComparison
                        (TopCat.of (ComplexPoint C)) 2).symm c),
                    isOrientedProjectiveCurveImage_mem
                      (isOrientedProjectiveCurveImage_mk Y.over C hConnected hSmooth
                        hProjective g c hc)⟩) :=
              congrArg _ (Subtype.ext hval.symm)
      | zero =>
        show properNumericalCurvePushforward f.left (Over.w f)
            (integralToNumericalCurveClass Y.over
              (0 : projectiveEffectiveCurveHomology Y.over)) =
          integralToNumericalCurveClass E.variety.over
            (projectiveEffectiveCurveHomologyMap f
              (0 : projectiveEffectiveCurveHomology Y.over))
        simp only [map_zero]
      | add x y hx hy ihx ihy =>
        have hxy : (⟨x + y, by
              rw [projectiveEffectiveCurveHomology_def]
              exact AddSubmonoid.add_mem _ hx hy⟩ :
            projectiveEffectiveCurveHomology Y.over) =
          (⟨x, by rw [projectiveEffectiveCurveHomology_def]; exact hx⟩ :
            projectiveEffectiveCurveHomology Y.over) +
          (⟨y, by rw [projectiveEffectiveCurveHomology_def]; exact hy⟩ :
            projectiveEffectiveCurveHomology Y.over) := rfl
        rw [hxy, map_add, map_add, map_add, map_add]
        exact congrArg₂ (· + ·) ihx ihy
    exact key β.1 (by rw [← projectiveEffectiveCurveHomology_def]; exact β.2)
  -- Numerical classes on `E` are determined by their degrees against
  -- invertible sheaves, and those degrees factor through homology.
  apply Subtype.ext
  apply degreeOnNumericalQuotient_jointly_injective E.variety
  funext L
  calc degreeOnNumericalQuotient E.variety.structureMap L
        (numericalInclusionPushforward i.left (Over.w i) d).1
      = degreeOnNumericalQuotient E.variety.structureMap L
          (integralToNumericalCurveClass E.variety.over
            (projectiveEffectiveCurveHomologyMap i β)) := by
        rw [BlowupCoefficientRings.numericalInclusionPushforward_coe, ← hβ]
        exact congrArg _ (hnat i)
    _ = homologicalCurveDegree E.variety L
          (projectiveEffectiveCurveHomologyMap i β) :=
        (homologicalCurveDegree_eq_degreeOnNumericalQuotient E.variety L _).symm
    _ = homologicalCurveDegree E.variety L
          (projectiveEffectiveCurveHomologyMap j β) := by rw [hmap]
    _ = degreeOnNumericalQuotient E.variety.structureMap L
          (integralToNumericalCurveClass E.variety.over
            (projectiveEffectiveCurveHomologyMap j β)) :=
        homologicalCurveDegree_eq_degreeOnNumericalQuotient E.variety L _
    _ = degreeOnNumericalQuotient E.variety.structureMap L
          (numericalInclusionPushforward j.left (Over.w j) d).1 := by
        rw [BlowupCoefficientRings.numericalInclusionPushforward_coe, ← hβ]
        exact congrArg _ (hnat j).symm

end HodgeAtoms
