module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.IsSectionClass
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.seidelVariety_nonempty
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numerical_inclusion_pushforward
public import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.integral_to_numerical_curve_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.analytic_manifold_orientation_fundamental_class

import HodgeAtoms.Nodes.«def».iritani.seidel_space.space.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.projective_effective_curve_homology.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.curve_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_fixed_pointwise.projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_fixed_pointwise.dichotomy
import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.rational_lift
import HodgeAtoms.Nodes.Concepts.torus_postcomp_preserves_fibre_degree.point_homotopy
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.generic_degree_fundamental_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dominant_graph_resolution.surjective
import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward.api.properNumericalCurvePushforward_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.target.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_is_curve
import TauCeti.AlgebraicGeometry.Curves.Degree.Pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_distinguished_insertions.complex_point_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.curve_vertical_proj_inj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.curve_vertical_path
import StacksFrontier.AlgebraicGeometry.Properties.NormalConnectedIntegral
import Mathlib.FieldTheory.IntermediateField.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.integral_homology_map_iso
import TauCeti.AlgebraicGeometry.Curves.Morphism
import StacksFrontier.AlgebraicGeometry.Variety.Curve.PullbackDegree

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "T₂" => TauCeti.SplitTorus.groupScheme ℂ (ULift Bool)
local notation "P" => MvPolynomial Bool ℂ

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

local notation "W[" X ", " I "]" => masterEquivariantTarget X I
local notation "F[" X ", " I "]" => ComplexPoint (W[X, I]).over
local notation "D[" X ", " I "]" => effectiveNumericalCurveClasses (W[X, I]).structureMap

/-- An effective algebraic homology class on the Seidel bundle with zero projection has the numerical class of an effective curve from the zero fibre. -/
theorem seidelVerticalEffectiveLift (k : ℤ) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    let E := seidelVarietyOf k W[X, I] (masterTarget_action_coordinates g)
    let P₁ : Over S := Over.mk (ProjectiveSpace.toBase (Fin 2) S)
    letI : SmoothOfRelativeDimension 1 P₁.hom := projective_space_smooth_relative_dimension 1
    letI : IsProjective P₁.hom :=
      ⟨⟨{ ambientDimension := 1
          immersion := 𝟙 P₁.left
          immersion_toBase := Category.id_comp _ }⟩⟩
    letI : ConnectedSpace P₁.left := projective_line_connected
    let πmap : C(ComplexPoint E.variety.over, ComplexPoint P₁) :=
      (⟨ComplexProjectiveSpace.projectivizationToComplexPoint (n := 1),
        ComplexProjectiveSpace.continuous_projectivizationToComplexPoint⟩ :
        C(_, ComplexPoint P₁)).comp
          ((seidelProjection k F[X, I]).comp E.points.symm.toContinuousMap)
    ∀ (j : (W[X, I]).over ⟶ E.variety.over)
      (_ : ∀ y, Point.map j y = E.points (seidelFibreZero k F[X, I] y)) [IsClosedImmersion j.left]
      (β : ↥(projectiveEffectiveCurveHomology E.variety.over)),
      homologyMap ℤ 2 (TopCat.ofHom πmap) (IntegralKronecker.homologyComparison _ 2 β.val) = 0 →
      ∃ e : D[X, I], (numericalInclusionPushforward j.left (Over.w j) e).val =
        integralToNumericalCurveClass E.variety.over β := by
  intro E P₁ πmap j hj instJ β hβ0
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : SmoothOfRelativeDimension 1 P₁.hom := projective_space_smooth_relative_dimension 1
  letI : IsProjective P₁.hom :=
    ⟨⟨{ ambientDimension := 1
        immersion := 𝟙 P₁.left
        immersion_toBase := Category.id_comp _ }⟩⟩
  letI : ConnectedSpace P₁.left := projective_line_connected
  let fundP : AlgebraicTopology.Singular.Homology ℤ (TopCat.of (ComplexPoint P₁)) 2 :=
    Classical.choose (integral_complex_fundamental_class 1 P₁)
  let x₀ : ComplexPoint P₁ := ComplexProjectiveSpace.projectivizationToComplexPoint
    (Projectivization.mk' ℂ seidelZeroVector)
  let clChart := chartAt (Fin 1 → ℂ) x₀
  have hx₀ : x₀ ∈ clChart.source := mem_chart_source _ _
  let relProj : AlgebraicTopology.Singular.Homology ℤ (TopCat.of (ComplexPoint P₁)) 2 →
      RelativeHomology ℤ (pointComplementPair x₀) 2 :=
    fun z => (relativeHomologyProjection ℤ (pointComplementPair x₀) 2).hom z
  have hfund : relProj fundP = chartLocalClass 1 clChart x₀ hx₀ :=
    (integral_complex_fundamental_class 1 P₁).choose_spec.1 x₀ clChart
      (IsManifold.chart_mem_maximalAtlas x₀) hx₀
  have hrel_zsmul : ∀ (n : ℤ) a, relProj (n • a) = n • relProj a :=
    fun n a => map_zsmul _ _ _
  have hrel_zero : relProj 0 = 0 := map_zero _
  have hinjZ : ∀ {a b : ℤ}, a • chartLocalClass 1 clChart x₀ hx₀ =
      b • chartLocalClass 1 clChart x₀ hx₀ → a = b :=
    fun h => (chartLocalClass_zsmul_bijective 1 clChart x₀ hx₀).1 h
  have key : ∀ x (hx : x ∈ projectiveEffectiveCurveHomology E.variety.over),
      homologyMap ℤ 2 (TopCat.ofHom πmap)
          (IntegralKronecker.homologyComparison _ 2 x) = 0 →
      ∃ e : D[X, I], (numericalInclusionPushforward j.left (Over.w j) e).val =
        integralToNumericalCurveClass E.variety.over ⟨x, hx⟩ := by
    intro x hx
    rw [projectiveEffectiveCurveHomology_def] at hx
    induction hx using AddSubmonoid.closure_induction with
    | mem x hxmem =>
      intro h0
      obtain ⟨C, hconn, hsmooth, hproj, f, c, hc, rfl⟩ :=
        isOrientedProjectiveCurveImage_iff.mp hxmem
      haveI := hconn
      haveI := hsmooth
      haveI := hproj
      haveI : AlgebraicGeometry.IsNoetherian C.left :=
        TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType C.hom
      haveI : Smooth C.hom := SmoothOfRelativeDimension.smooth 1 C.hom
      haveI : AlgebraicGeometry.IsIntegral C.left :=
        Stacks.AlgebraicGeometry.isIntegral_of_smooth_of_connectedSpace C.hom
      haveI : AlgebraicGeometry.IsIntegral (P₁).left :=
        HodgeAtoms.TwistInvariance.projectiveSpace_fin_isIntegral ℂ 1
      letI : C.left.Over S := ⟨C.hom⟩
      haveI : AlgebraicGeometry.IsProper (C.left ↘ S) :=
        inferInstanceAs (AlgebraicGeometry.IsProper C.hom)
      haveI : AlgebraicGeometry.SmoothOfRelativeDimension 1 (C.left ↘ S) := hsmooth
      haveI hCcurve : C.left.IsCurveOver ℂ :=
        AlgebraicGeometry.Scheme.IsCurveOver.of_smooth ℂ C.left
      obtain ⟨d, hdprop⟩ := seidelAlgebraicProjection E
      have hπd : TopCat.ofHom πmap = TopCat.ofHom (Point.continuousMap d) := by
        apply TopCat.ext
        intro z
        show πmap z = Point.map d z
        rw [hdprop z]
        rfl
      have h0' : homologyMap ℤ 2 (TopCat.ofHom πmap)
          (homologyMap ℤ 2 (TopCat.ofHom (Point.continuousMap f)) c) = 0 := by
        have h1 := h0
        rw [IntegralKronecker.homologyComparison_naturality,
          AddEquiv.apply_symm_apply] at h1
        exact h1
      have hcompTop : (TopCat.ofHom (Point.continuousMap f)) ≫ (TopCat.ofHom πmap) =
          TopCat.ofHom (Point.continuousMap (f ≫ d)) := by
        rw [hπd]
        ext z
        rfl
      have hhom0 : homologyMap ℤ 2
          (TopCat.ofHom (Point.continuousMap (f ≫ d))) c = 0 := by
        have hcomp : homologyMap ℤ 2
            ((TopCat.ofHom (Point.continuousMap f)) ≫ (TopCat.ofHom πmap)) c =
            homologyMap ℤ 2 (TopCat.ofHom πmap)
              (homologyMap ℤ 2 (TopCat.ofHom (Point.continuousMap f)) c) :=
          congrFun (congrArg DFunLike.coe
            (AlgebraicTopology.Singular.homologyMap_comp ℤ 2
              (TopCat.ofHom (Point.continuousMap f)) (TopCat.ofHom πmap))) _
        rw [hcompTop] at hcomp
        rw [hcomp]
        exact h0'
      by_cases hconst : ∃ y, ∀ x, (f ≫ d).left x = y
      · obtain ⟨y₀, hy₀⟩ := hconst
        haveI : JacobsonSpace C.left := LocallyOfFiniteType.jacobsonSpace C.hom
        have hdense : Dense (closedPoints C.left) :=
          dense_iff_closure_eq.mpr closure_closedPoints
        obtain ⟨x₀⟩ : Nonempty C.left := inferInstance
        obtain ⟨q, -, hqclosed⟩ :=
          hdense.inter_open_nonempty _ isOpen_univ ⟨x₀, Set.mem_univ _⟩
        have hqclosed' : IsClosed ({q} : Set C.left) :=
          mem_closedPoints_iff.mp hqclosed
        let z₀ : ComplexPoint C :=
          Over.homMk (pointOfClosedPoint C.hom q hqclosed')
            (pointOfClosedPoint_comp C.hom q hqclosed')
        obtain ⟨⟨v, w₀⟩, huv⟩ : ∃ p : SeidelVector × ComplexPoint (W[X, I]).over,
            seidelMk k p.1 p.2 = E.points.symm (Point.map f z₀) :=
          Quotient.exists_rep _
        have hconst_pt : ∀ z : ComplexPoint C,
            Point.map (f ≫ d) z = Point.map (f ≫ d) z₀ := by
          intro z
          apply complexPoint_eq_of_underlying_eq
          rw [Point.underlying_map, Point.underlying_map, hy₀, hy₀]
        have hmapcomp : ∀ z : ComplexPoint C, Point.map (f ≫ d) z =
            Point.map d (Point.map f z) := by
          intro z
          apply complexPoint_eq_of_underlying_eq
          simp only [Point.underlying_map, Over.comp_left]
          rfl
        have hfibre : ∀ z : ComplexPoint C, ∃ y, E.points (seidelMk k v y) =
            Point.map f z := by
          intro z
          obtain ⟨⟨v', y'⟩, huv'⟩ : ∃ p : SeidelVector × ComplexPoint (W[X, I]).over,
              seidelMk k p.1 p.2 = E.points.symm (Point.map f z) :=
            Quotient.exists_rep _
          have hprojz : seidelProjection k (ComplexPoint (W[X, I]).over)
              (E.points.symm (Point.map f z)) =
              Projectivization.mk' ℂ v := by
            apply seidelProjectivizationToComplexPoint_injective
            rw [← hdprop (Point.map f z), ← hmapcomp z, hconst_pt z, hmapcomp z₀,
              hdprop (Point.map f z₀), ← huv, seidelProjection_mk]
          have hmk : Projectivization.mk' ℂ v' = Projectivization.mk' ℂ v := by
            rw [← hprojz, ← huv', seidelProjection_mk]
          obtain ⟨s, hs⟩ := (Projectivization.mk'_eq_mk'_iff ℂ v' v).mp hmk
          have hmkv : s • v = v' := hs
          refine ⟨(s⁻¹ ^ k) • y', ?_⟩
          have h1 : seidelMk k v ((s⁻¹ ^ k) • y') = seidelMk k v' y' :=
            (seidelMk_eq_seidelMk_iff k _).mpr ⟨s⁻¹, by rw [← hmkv, inv_smul_smul], rfl⟩
          rw [h1, huv']
          exact E.points.apply_symm_apply _
        obtain ⟨i_v, gC, hi_v, hf_eq⟩ := seidelRationalFibreLift E f v hfibre
        obtain ⟨γpath, hγ0, hγ1⟩ := exists_seidelVector_path_to_zero v
        have hcont_mk : Continuous
            (fun p : SeidelVector × ComplexPoint (W[X, I]).over =>
              seidelMk k p.1 p.2) :=
          continuous_quotient_mk'
        have hhomotopy : (Point.continuousMap i_v).Homotopic
            (Point.continuousMap j) := by
          refine ⟨⟨⟨fun p => E.points (seidelMk k (γpath p.1) p.2),
            E.points.continuous.comp (hcont_mk.comp
              ((γpath.continuous.comp continuous_fst).prodMk continuous_snd))⟩,
            fun y => ?_, fun y => ?_⟩⟩
          · show E.points (seidelMk k (γpath 0) y) = Point.map i_v y
            rw [hγ0, hi_v]
          · show E.points (seidelMk k (γpath 1) y) = Point.map j y
            rw [hγ1, hj y, seidelFibreZero_apply]
        have hpt : TopCat.ofHom (Point.continuousMap (gC ≫ i_v)) =
            (TopCat.ofHom (Point.continuousMap gC)) ≫
              (TopCat.ofHom (Point.continuousMap i_v)) := by
          ext x
          rfl
        have hpt' : TopCat.ofHom (Point.continuousMap (gC ≫ j)) =
            (TopCat.ofHom (Point.continuousMap gC)) ≫
              (TopCat.ofHom (Point.continuousMap j)) := by
          ext x
          rfl
        have hβval : IntegralKronecker.integralHomologyMap 2
              (TopCat.ofHom (Point.continuousMap f))
              ((IntegralKronecker.homologyComparison
                (TopCat.of (ComplexPoint C)) 2).symm c) =
            IntegralKronecker.integralHomologyMap 2
              (TopCat.ofHom (Point.continuousMap j))
              (IntegralKronecker.integralHomologyMap 2
                (TopCat.ofHom (Point.continuousMap gC))
                ((IntegralKronecker.homologyComparison
                  (TopCat.of (ComplexPoint C)) 2).symm c)) := by
          rw [← hf_eq, hpt]
          rw [show IntegralKronecker.integralHomologyMap 2
                ((TopCat.ofHom (Point.continuousMap gC)) ≫
                  (TopCat.ofHom (Point.continuousMap i_v)))
                ((IntegralKronecker.homologyComparison
                  (TopCat.of (ComplexPoint C)) 2).symm c) =
              IntegralKronecker.integralHomologyMap 2
                (TopCat.ofHom (Point.continuousMap i_v))
                (IntegralKronecker.integralHomologyMap 2
                  (TopCat.ofHom (Point.continuousMap gC))
                  ((IntegralKronecker.homologyComparison
                    (TopCat.of (ComplexPoint C)) 2).symm c)) from
            congrFun (congrArg DFunLike.coe
              (IntegralKronecker.integralHomologyMap_comp _ _)) _]
          rw [integralHomologyMap_eq_of_homotopic 2 _ _ hhomotopy]
          rfl
        have hβ'mem : IntegralKronecker.integralHomologyMap 2
              (TopCat.ofHom (Point.continuousMap gC))
              ((IntegralKronecker.homologyComparison
                (TopCat.of (ComplexPoint C)) 2).symm c) ∈
            projectiveEffectiveCurveHomology (W[X, I]).over := by
          rw [projectiveEffectiveCurveHomology_def]
          exact AddSubmonoid.subset_closure
            (isOrientedProjectiveCurveImage_mk _ C hconn hsmooth hproj gC c hc)
        have hnumW : integralToNumericalCurveClass (W[X, I]).over
            ⟨IntegralKronecker.integralHomologyMap 2
              (TopCat.ofHom (Point.continuousMap gC))
              ((IntegralKronecker.homologyComparison
                (TopCat.of (ComplexPoint C)) 2).symm c), hβ'mem⟩ =
            numericalCurveClassOfMap (W[X, I]).over.hom gC.left :=
          integralToNumericalCurveClass_apply_generator (W[X, I]).over C gC c hc
        haveI : IsProper j.left := by
          haveI : IsProper (j.left ≫ E.variety.over.hom) := by
            rw [j.w]; infer_instance
          exact IsProper.of_comp j.left E.variety.over.hom
        have hfbase : gC.left ≫ (W[X, I]).over.hom = C.left ↘ S := gC.w
        have hpushcomp : HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward.properNumericalCurvePushforward j.left (Over.w j)
              (numericalCurveClassOfMap (W[X, I]).over.hom gC.left) =
            numericalCurveClassOfMap E.variety.over.hom (gC ≫ j).left :=
          HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward.properNumericalCurvePushforward_numericalCurveClassOfMap_comp
            j.left (Over.w j) gC.left hfbase
        have hnumE : integralToNumericalCurveClass E.variety.over
            ⟨IntegralKronecker.integralHomologyMap 2
              (TopCat.ofHom (Point.continuousMap (gC ≫ j)))
              ((IntegralKronecker.homologyComparison
                (TopCat.of (ComplexPoint C)) 2).symm c),
              isOrientedProjectiveCurveImage_mem
                (isOrientedProjectiveCurveImage_mk _ C hconn hsmooth hproj (gC ≫ j) c hc)⟩ =
            numericalCurveClassOfMap E.variety.over.hom (gC ≫ j).left :=
          integralToNumericalCurveClass_apply_generator E.variety.over C (gC ≫ j) c hc
        refine ⟨⟨integralToNumericalCurveClass (W[X, I]).over
          ⟨IntegralKronecker.integralHomologyMap 2
            (TopCat.ofHom (Point.continuousMap gC))
            ((IntegralKronecker.homologyComparison
              (TopCat.of (ComplexPoint C)) 2).symm c), hβ'mem⟩,
          integralToNumericalCurveClass_mem_effective _
            ⟨IntegralKronecker.integralHomologyMap 2
              (TopCat.ofHom (Point.continuousMap gC))
              ((IntegralKronecker.homologyComparison
                (TopCat.of (ComplexPoint C)) 2).symm c), hβ'mem⟩⟩, ?_⟩
        calc (numericalInclusionPushforward j.left (Over.w j)
              ⟨integralToNumericalCurveClass (W[X, I]).over
                ⟨IntegralKronecker.integralHomologyMap 2
                  (TopCat.ofHom (Point.continuousMap gC))
                  ((IntegralKronecker.homologyComparison
                    (TopCat.of (ComplexPoint C)) 2).symm c), hβ'mem⟩,
                integralToNumericalCurveClass_mem_effective _
                  ⟨IntegralKronecker.integralHomologyMap 2
                    (TopCat.ofHom (Point.continuousMap gC))
                    ((IntegralKronecker.homologyComparison
                      (TopCat.of (ComplexPoint C)) 2).symm c), hβ'mem⟩⟩).val
            = HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward.properNumericalCurvePushforward j.left (Over.w j)
              (integralToNumericalCurveClass (W[X, I]).over
                ⟨IntegralKronecker.integralHomologyMap 2
                  (TopCat.ofHom (Point.continuousMap gC))
                  ((IntegralKronecker.homologyComparison
                    (TopCat.of (ComplexPoint C)) 2).symm c), hβ'mem⟩) :=
              HodgeAtoms.BlowupCoefficientRings.numericalInclusionPushforward_coe _ _ _
          _ = numericalCurveClassOfMap E.variety.over.hom (gC ≫ j).left := by
              rw [hnumW]; exact hpushcomp
          _ = integralToNumericalCurveClass E.variety.over
              ⟨IntegralKronecker.integralHomologyMap 2
                (TopCat.ofHom (Point.continuousMap (gC ≫ j)))
                ((IntegralKronecker.homologyComparison
                  (TopCat.of (ComplexPoint C)) 2).symm c),
                isOrientedProjectiveCurveImage_mem
                  (isOrientedProjectiveCurveImage_mk _ C hconn hsmooth hproj (gC ≫ j) c hc)⟩ :=
              hnumE.symm
          _ = integralToNumericalCurveClass E.variety.over ⟨_, _⟩ := by
              congr 1
              apply Subtype.ext
              have hcomp : IntegralKronecker.integralHomologyMap 2
                    (TopCat.ofHom (Point.continuousMap (gC ≫ j)))
                    ((IntegralKronecker.homologyComparison
                      (TopCat.of (ComplexPoint C)) 2).symm c) =
                  IntegralKronecker.integralHomologyMap 2
                    (TopCat.ofHom (Point.continuousMap j))
                    (IntegralKronecker.integralHomologyMap 2
                      (TopCat.ofHom (Point.continuousMap gC))
                      ((IntegralKronecker.homologyComparison
                        (TopCat.of (ComplexPoint C)) 2).symm c)) := by
                rw [hpt']
                exact congrFun (congrArg DFunLike.coe
                  (IntegralKronecker.integralHomologyMap_comp _ _)) _
              exact hcomp.trans hβval.symm
      · exfalso
        haveI : (P₁).left.IsCurveOver ℂ := projectiveLine_isCurveOver
        have hdom : AlgebraicGeometry.IsDominant (f ≫ d).left := by
          have cc : Stacks.AlgebraicGeometry.IsCurve ℂ C.hom :=
            (Stacks.AlgebraicGeometry.isCurve_iff ℂ C.hom).mpr
              ⟨{},
                AlgebraicGeometry.Scheme.IsCurveOver.topologicalKrullDim_eq_one ℂ⟩
          have cp : Stacks.AlgebraicGeometry.IsCurve ℂ (P₁).hom :=
            (Stacks.AlgebraicGeometry.isCurve_iff ℂ (P₁).hom).mpr
              ⟨{},
                AlgebraicGeometry.Scheme.IsCurveOver.topologicalKrullDim_eq_one ℂ⟩
          exact Stacks.AlgebraicGeometry.isDominant_of_not_constant ℂ C.hom (P₁).hom
            (f ≫ d).left hconst
        haveI := hdom
        haveI : AlgebraicGeometry.IsProper (f ≫ d).left := by
          haveI : AlgebraicGeometry.IsProper ((f ≫ d).left ≫ (P₁).hom) := by
            rw [(f ≫ d).w]; infer_instance
          exact AlgebraicGeometry.IsProper.of_comp (f ≫ d).left (P₁).hom
        haveI : SmoothOfRelativeDimension 1 (P₁).hom :=
          projective_space_smooth_relative_dimension 1
        have hsurj : Function.Surjective (Point.continuousMap (f ≫ d)) :=
          dominantProperSurjectivePoints C P₁ (f ≫ d)
        obtain ⟨hdom', e, he_some, hhom, -⟩ :=
          generic_degree_fundamental_class 1 C P₁ (f ≫ d) hsurj
        have hc_eq : c = Classical.choose (ExistsUnique.exists
            (analytic_manifold_orientation_fundamental_class 1 C).2.2.2) := by
          apply (analytic_manifold_orientation_fundamental_class 1 C).2.2.2.unique hc
          intro x φ hφ hx
          exact Classical.choose_spec (ExistsUnique.exists
            (analytic_manifold_orientation_fundamental_class 1 C).2.2.2) x φ hφ hx
        have hfund_an : Classical.choose (integral_complex_fundamental_class 1 P₁) =
            Classical.choose (ExistsUnique.exists
              (analytic_manifold_orientation_fundamental_class 1 P₁).2.2.2) := by
          apply (integral_complex_fundamental_class 1 P₁).unique
          · exact (integral_complex_fundamental_class 1 P₁).choose_spec.1
          · intro x φ hφ hx
            exact Classical.choose_spec (ExistsUnique.exists
              (analytic_manifold_orientation_fundamental_class 1 P₁).2.2.2) x φ hφ hx
        have hdeg : homologyMap ℤ 2 (TopCat.ofHom (Point.continuousMap (f ≫ d))) c =
            (e : ℤ) • fundP := by
          show homologyMap ℤ 2 (TopCat.ofHom (Point.continuousMap (f ≫ d))) c =
            (e : ℤ) • Classical.choose (integral_complex_fundamental_class 1 P₁)
          rw [hc_eq, hfund_an]
          exact_mod_cast hhom
        rw [hhom0] at hdeg
        have he0 : (e : ℤ) = 0 := by
          apply hinjZ (b := 0)
          rw [← hfund, ← hrel_zsmul, ← hdeg, hrel_zero, zero_zsmul]
        have hd : TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (f ≫ d).left).obj
              projectiveLineO1) = (e : ℤ) := by
          haveI : (f ≫ d).left.IsOver (Spec (CommRingCat.of ℂ)) := ⟨(f ≫ d).w⟩
          haveI : AlgebraicGeometry.IsFinite (f ≫ d).left :=
            AlgebraicGeometry.Scheme.Hom.isFinite_of_isDominant_of_isCurveOver
              (k := ℂ) (f ≫ d).left
          haveI : IsProjective ((P₁).left ↘ Spec (CommRingCat.of ℂ)) :=
            ⟨⟨{ ambientDimension := 1, immersion := 𝟙 (P₁).left,
                immersion_toBase := Category.id_comp _ }⟩⟩
          haveI : AlgebraicGeometry.IsProper ((P₁).left ↘ Spec (CommRingCat.of ℂ)) :=
            inferInstance
          haveI : TauCeti.AlgebraicGeometry.RelativeDimensionLE 1
              ((P₁).left ↘ Spec (CommRingCat.of ℂ)) :=
            inferInstanceAs (TauCeti.AlgebraicGeometry.RelativeDimensionLE 1 (P₁).hom)
          haveI : FiniteDimensional ℂ
              (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
                (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial C.left).obj 0) :=
            finiteDimensional_cohomology_of_isProper ℂ C.left _ 0
          haveI : FiniteDimensional ℂ
              (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
                (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial C.left).obj 1) :=
            finiteDimensional_cohomology_of_isProper ℂ C.left _ 1
          haveI : FiniteDimensional ℂ
              (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
                (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial (P₁).left).obj 0) :=
            finiteDimensional_cohomology_of_isProper ℂ (P₁).left _ 0
          haveI : FiniteDimensional ℂ
              (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
                (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial (P₁).left).obj 1) :=
            finiteDimensional_cohomology_of_isProper ℂ (P₁).left _ 1
          have h := TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_pullback_of_isDominant
            ℂ (f ≫ d).left (TauCeti.AlgebraicGeometry.LineBundleClass.mk projectiveLineO1)
          simp only [TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk,
            TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk,
            projectiveLineO1_eulerDegree, mul_one] at h
          rw [h]
          have hfin : Module.finrank ↥((f ≫ d).left.functionFieldMap.hom.fieldRange)
              ↥C.left.functionField = e := by
            letI : Algebra (P₁).left.functionField C.left.functionField :=
              ((f ≫ d).left.functionFieldAlgHom ℂ).toRingHom.toAlgebra
            have hhom_eq : ((f ≫ d).left.functionFieldAlgHom ℂ).toRingHom =
                (f ≫ d).left.functionFieldMap.hom :=
              RingHom.ext fun a =>
                AlgebraicGeometry.Scheme.Hom.functionFieldAlgHom_apply ℂ (f ≫ d).left a
            have hfr0 := AlgHom.finrank_fieldRange ((f ≫ d).left.functionFieldAlgHom ℂ)
              (fun z => rfl)
            have hfr : Module.finrank ↥((f ≫ d).left.functionFieldMap.hom.fieldRange)
                ↥C.left.functionField =
                @Module.finrank (P₁).left.functionField C.left.functionField _ _
                  (@Algebra.toModule _ _ _ _
                    ((f ≫ d).left.functionFieldAlgHom ℂ).toRingHom.toAlgebra) := by
              rw [← hhom_eq]
              exact hfr0
            unfold finiteFunctionFieldExtensionAlongMorphism at he_some
            split at he_some
            · have hfinrank :
                  @Module.finrank (P₁).left.functionField C.left.functionField _ _
                    (@Algebra.toModule _ _ _ _
                      ((f ≫ d).left.functionFieldAlgHom ℂ).toRingHom.toAlgebra) = e :=
                Option.some.inj he_some
              rw [hfr, hfinrank]
            · simp at he_some
          rw [hfin]
        rcases projectiveLineDegreeDichotomy C (f ≫ d) hCcurve with
          ⟨-, hconst'⟩ | ⟨hdpos, -⟩
        · exact hconst hconst'
        · have hdpos' : (0 : ℤ) < TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
              ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (f ≫ d).left).obj
                projectiveLineO1) := hdpos
          rw [hd, he0] at hdpos'
          exact (lt_irrefl 0 hdpos').elim
    | zero =>
      intro _
      refine ⟨0, ?_⟩
      have hz : (⟨(0 : IntegralSingularHomology 2 (ComplexPoint E.variety.over)),
          AddSubmonoid.zero_mem _⟩ :
          ↥(projectiveEffectiveCurveHomology E.variety.over)) = 0 := Subtype.ext rfl
      rw [hz, map_zero, map_zero]
      rfl
    | add x y hxcl hycl ihx ihy =>
      intro h0
      have hx' : x ∈ projectiveEffectiveCurveHomology E.variety.over := by
        rw [projectiveEffectiveCurveHomology_def]; exact hxcl
      have hy' : y ∈ projectiveEffectiveCurveHomology E.variety.over := by
        rw [projectiveEffectiveCurveHomology_def]; exact hycl
      obtain ⟨mx, hmx⟩ := seidelProjectionEffectiveDegree X I g k ⟨x, hx'⟩
      obtain ⟨my, hmy⟩ := seidelProjectionEffectiveDegree X I g k ⟨y, hy'⟩
      have hmx' : homologyMap ℤ 2 (TopCat.ofHom πmap)
          (IntegralKronecker.homologyComparison _ 2 x) = (mx : ℤ) • fundP := hmx
      have hmy' : homologyMap ℤ 2 (TopCat.ofHom πmap)
          (IntegralKronecker.homologyComparison _ 2 y) = (my : ℤ) • fundP := hmy
      have hsum0 : ((mx + my : ℕ) : ℤ) • fundP = 0 := by
        have h1 : homologyMap ℤ 2 (TopCat.ofHom πmap)
            (IntegralKronecker.homologyComparison _ 2 (x + y)) = 0 := h0
        rw [map_add, map_add, hmx', hmy', ← add_zsmul] at h1
        have h2 : ((mx : ℤ) + (my : ℤ)) = ((mx + my : ℕ) : ℤ) := by exact_mod_cast rfl
        rw [← h2]
        exact h1
      have hmn : mx + my = 0 := by
        have h1 : ((mx + my : ℕ) : ℤ) • chartLocalClass 1 clChart x₀ hx₀ = 0 := by
          rw [← hfund, ← hrel_zsmul, hsum0, hrel_zero]
        have h2 := hinjZ (a := ((mx + my : ℕ) : ℤ)) (b := 0) (by rw [h1, zero_zsmul])
        exact_mod_cast h2
      have hmx0 : mx = 0 := by omega
      have hmy0 : my = 0 := by omega
      obtain ⟨ex, hex⟩ := ihx hx' (by rw [hmx', hmx0]; simp)
      obtain ⟨ey, hey⟩ := ihy hy' (by rw [hmy', hmy0]; simp)
      refine ⟨ex + ey, ?_⟩
      calc (numericalInclusionPushforward j.left (Over.w j) (ex + ey)).val
          = (numericalInclusionPushforward j.left (Over.w j) ex).val +
            (numericalInclusionPushforward j.left (Over.w j) ey).val :=
            congrArg Subtype.val (map_add _ ex ey)
        _ = integralToNumericalCurveClass E.variety.over ⟨x, hx'⟩ +
            integralToNumericalCurveClass E.variety.over ⟨y, hy'⟩ := by rw [hex, hey]
        _ = integralToNumericalCurveClass E.variety.over ⟨x + y, _⟩ :=
            (map_add (integralToNumericalCurveClass E.variety.over) ⟨x, hx'⟩ ⟨y, hy'⟩).symm
  exact key β.val β.property hβ0

end HodgeAtoms
