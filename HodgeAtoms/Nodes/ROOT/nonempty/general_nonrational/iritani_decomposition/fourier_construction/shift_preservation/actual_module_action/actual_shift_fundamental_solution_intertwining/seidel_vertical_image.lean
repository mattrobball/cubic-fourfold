module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.forward_section_comparison


public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes

public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.IsSectionClass
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_fibre_homology.api
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group_public.borelGeneratedCurveSubgroup.ordinary_apply.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.master_ordinary_torsion
import HodgeAtoms.Nodes.«def».iritani.seidel_space.space.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.bulk_trr_stable_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
import TauCeti.AlgebraicTopology.Singular.BettiNumber
public noncomputable section
open AlgebraicTopology.Singular


open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped MonObj BigOperators TensorProduct

namespace HodgeAtoms

set_option quotPrecheck false

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Index" => {a : ℕ // 0 < a}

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
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

local notation "Pt" => Spec (CommRingCat.of ℂ)


local notation "pt₀" => Over.mk (𝟙 Pt)
local notation "H₂[" Y "]" => IntegralSingularHomology 2 (ComplexPoint (Y).over)
attribute [local instance high] SubMulAction.mulAction

/-- For the master degeneration with smooth integral center of codimension at least two and either unit weight, take a morphism inducing either distinguished fibre inclusion on complex points. The image of any genus-zero stable-map homology class of numerical degree d, or the zero class for d zero, projects to zero on the line. For every weight-k homogeneous lift its Borel image belongs to the generated subgroup and has equivariant numerical class the inverse master coordinates of the ordinary coordinate of d. -/
@[blueprint "HodgeAtoms.seidelVerticalImage"]
theorem seidelVerticalImage (k : ℤ) (hk : k = -1 ∨ k = 1) (d : D[X, I]) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    let Y := W[X, I]
    let E := seidelVarietyOf k W[X, I] (masterTarget_action_coordinates g)
    letI : LocallyOfFiniteType (pt₀).hom := inferInstanceAs (LocallyOfFiniteType (𝟙 Pt))
    let z : EquivariantNumericalCurveGroup (W[X, I]).over :=
      (masterCurveCoordinates X.over I r hr hcodim g).symm
        ((MasterCurveCoordinate.finAddEquiv N₁[X.over]).symm
          (masterEffectiveOrdinaryCoordinate X I r hr hcodim g d).val)
  let P := Over.mk (ProjectiveSpace.toBase (Fin 2) Pt)
  letI : SmoothOfRelativeDimension 1 P.hom := projective_space_smooth_relative_dimension 1
  letI : IsProjective P.hom :=
    ⟨⟨{ ambientDimension := 1
        immersion := 𝟙 P.left
        immersion_toBase := Category.id_comp _ }⟩⟩
  letI : ConnectedSpace P.left := projective_line_connected
  let π : C(ComplexPoint E.variety.over, ComplexPoint P) :=
    (⟨ComplexProjectiveSpace.projectivizationToComplexPoint (n := 1),
      ComplexProjectiveSpace.continuous_projectivizationToComplexPoint⟩ :
      C(_, ComplexPoint P)).comp
        ((seidelProjection k (ComplexPoint Y.over)).comp E.points.symm.toContinuousMap)
  ∀ (u : Y.over ⟶ E.variety.over),
    ((∀ y, Point.map u y = E.points (seidelFibreZero k (ComplexPoint Y.over) y)) ∨
     (∀ y, Point.map u y = E.points (seidelFibreInfinity k (ComplexPoint Y.over) y))) →
    ∀ c : H₂[Y], ((d = 0 ∧ c = 0) ∨ c ∈ representedStableMapHomologyClasses Y.over d) →
    let a := IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (Point.continuousMap u)) c
    homologyMap ℤ 2 (TopCat.ofHom π) (IntegralKronecker.homologyComparison _ 2 a) = 0 ∧
    ∀ (φ : C(SeidelVector, (Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ) : Type)))
      (hφ : ∀ (s : ℂˣ) (v : SeidelVector), (φ (s • v)).val = ((s ^ k : ℂˣ) : ℂ) • (φ v).val), ∃ hc : homologyMap ℤ 2 (E.toBorel φ hφ) (IntegralKronecker.homologyComparison _ 2 a) ∈
          borelGeneratedCurveSubgroup Y.over,
        (QuotientAddGroup.mk ⟨_, hc⟩ : EquivariantNumericalCurveGroup Y.over) = z := by
  let := masterTargetModObj g
  let := masterTargetMulAction g
  let := masterTarget_continuousSMul g
  let Y := W[X, I]
  let E := seidelVarietyOf k W[X, I] (masterTarget_action_coordinates g)
  let : LocallyOfFiniteType (pt₀).hom := inferInstanceAs (LocallyOfFiniteType (𝟙 Pt))
  let P := Over.mk (ProjectiveSpace.toBase (Fin 2) Pt)
  let π : C(ComplexPoint E.variety.over, ComplexPoint P) :=
    (⟨ComplexProjectiveSpace.projectivizationToComplexPoint (n := 1),
      ComplexProjectiveSpace.continuous_projectivizationToComplexPoint⟩ :
      C(_, ComplexPoint P)).comp
        ((seidelProjection k (ComplexPoint Y.over)).comp E.points.symm.toContinuousMap)
  refine fun u hu c hc => ?_
  let a := IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (Point.continuousMap u)) c
  constructor
  · have hconst : ∃ p : ComplexPoint P,
        ∀ y : ComplexPoint Y.over, π (Point.continuousMap u y) = p := by
      rcases hu with hu0 | huInf
      · refine ⟨ComplexProjectiveSpace.projectivizationToComplexPoint (n := 1)
            (Projectivization.mk' ℂ seidelZeroVector), fun y => ?_⟩
        change ComplexProjectiveSpace.projectivizationToComplexPoint (n := 1)
            (seidelProjection k (ComplexPoint Y.over) (E.points.symm (Point.map u y))) = _
        rw [hu0 y, E.points.symm_apply_apply, seidelProjection_fibreZero]
      · refine ⟨ComplexProjectiveSpace.projectivizationToComplexPoint (n := 1)
            (Projectivization.mk' ℂ seidelInfinityVector), fun y => ?_⟩
        change ComplexProjectiveSpace.projectivizationToComplexPoint (n := 1)
            (seidelProjection k (ComplexPoint Y.over) (E.points.symm (Point.map u y))) = _
        rw [huInf y, E.points.symm_apply_apply, seidelProjection_fibreInfinity]
    obtain ⟨p, hp⟩ := hconst
    let f₁ : TopCat.of (ComplexPoint Y.over) ⟶ TopCat.of PUnit.{1} :=
      TopCat.ofHom (ContinuousMap.const _ PUnit.unit)
    let f₂ : TopCat.of PUnit.{1} ⟶ TopCat.of (ComplexPoint P) :=
      TopCat.ofHom (ContinuousMap.const PUnit.{1} p)
    have hcomp : TopCat.ofHom (Point.continuousMap u) ≫ TopCat.ofHom π = f₁ ≫ f₂ := by
      ext y : 1
      exact hp y
    have : Subsingleton (Homology ℤ (TopCat.of PUnit.{1}) 2) :=
      TauCeti.subsingleton_singularHomology_of_totallyDisconnectedSpace ℤ PUnit.{1}
        (j := 2) (by decide)
    change homologyMap ℤ 2 (TopCat.ofHom π) (IntegralKronecker.homologyComparison _ 2
      (IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (Point.continuousMap u)) c)) = 0
    rw [IntegralKronecker.homologyComparison_naturality 2 (TopCat.ofHom (Point.continuousMap u)) c,
      ← LinearMap.comp_apply,
      ← homologyMap_comp ℤ 2 (TopCat.ofHom (Point.continuousMap u)) (TopCat.ofHom π),
      hcomp, homologyMap_comp ℤ 2 f₁ f₂, LinearMap.comp_apply]
    have h0 : homologyMap ℤ 2 f₁
        (IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint Y.over)) 2 c) = 0 :=
      Subsingleton.elim _ 0
    rw [h0, map_zero]
  · intro φ hφ
    have hq_exists : ∃ hmem : c ∈ projectiveEffectiveCurveHomology Y.over,
        (⟨integralToNumericalCurveClass Y.over ⟨c, hmem⟩,
          integralToNumericalCurveClass_mem_effective Y.over ⟨c, hmem⟩⟩ : D[X, I]) = d := by
      rcases hc with ⟨hd0, hc0⟩ | ⟨n, F, hF⟩
      · refine ⟨by rw [hc0]; exact zero_mem _, ?_⟩
        apply Subtype.ext
        have hq0 : (⟨c, by rw [hc0]; exact zero_mem _⟩ :
            ↥(projectiveEffectiveCurveHomology Y.over)) = 0 := Subtype.ext hc0
        rw [hq0, hd0]
        exact map_zero (integralToNumericalCurveClass Y.over)
      · refine ⟨stableMap_mem_projectiveEffectiveCurveHomology Y F, ?_⟩
        apply Subtype.ext
        exact (integralToNumericalCurveClass_of_stableMap Y F).trans hF
    obtain ⟨hmem, hnum⟩ := hq_exists
    let q : ↥(projectiveEffectiveCurveHomology Y.over) := ⟨c, hmem⟩
    have hfib : IntegralKronecker.integralHomologyMap 2
          (TopCat.ofHom (Point.continuousMap u) ≫ E.toBorel φ hφ) =
        IntegralKronecker.integralHomologyMap 2 (borelFibreInclusion (ComplexPoint Y.over) 2) :=
      seidelFibreHomology E φ hφ (TopCat.ofHom (Point.continuousMap u)) hu
    have heq_borel : homologyMap ℤ 2 (E.toBorel φ hφ)
          (IntegralKronecker.homologyComparison _ 2 a) =
        homologyMap ℤ 2 (borelFibreInclusion (ComplexPoint Y.over) 2)
          (IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint Y.over)) 2 q.1) := by
      change homologyMap ℤ 2 (E.toBorel φ hφ)
          (IntegralKronecker.homologyComparison _ 2
            (IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (Point.continuousMap u)) c)) = _
      rw [IntegralKronecker.homologyComparison_naturality 2 (TopCat.ofHom (Point.continuousMap u)) c,
        ← LinearMap.comp_apply,
        ← homologyMap_comp ℤ 2 (TopCat.ofHom (Point.continuousMap u)) (E.toBorel φ hφ),
        ← IntegralKronecker.homologyComparison_naturality 2
          (TopCat.ofHom (Point.continuousMap u) ≫ E.toBorel φ hφ) c,
        hfib,
        IntegralKronecker.homologyComparison_naturality 2
          (borelFibreInclusion (ComplexPoint Y.over) 2) c]
    obtain ⟨hcb, hmk⟩ := ordinaryEquivariantCurveClass_mem_borelGenerated Y.over q
    rw [heq_borel]
    refine ⟨hcb, hmk.trans ?_⟩
    have hord : ordinaryEquivariantCurveClass Y.over q = masterOrdinaryCurveClass X I g q :=
      (congrArg (fun F => F q)
        (masterOrdinaryCurveClass_eq_ordinaryEquivariantCurveClass X I g)).symm
    rw [hord]
    apply (masterCurveCoordinates X.over I r hr hcodim g).eq_symm_apply.mpr
    rw [masterOrdinaryCurveClass_coords, hnum]

end HodgeAtoms
