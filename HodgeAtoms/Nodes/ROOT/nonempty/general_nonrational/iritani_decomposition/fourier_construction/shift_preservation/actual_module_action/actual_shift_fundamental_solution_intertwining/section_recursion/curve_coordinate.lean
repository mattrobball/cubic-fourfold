module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.IsSectionClass
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.seidelVariety_nonempty
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numerical_inclusion_pushforward
public import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction

import HodgeAtoms.Nodes.«def».iritani.seidel_space.space.api
import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.borel_independent
import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.fibre.api
import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.pairing.api
import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.affine_lift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_fibre_homology.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.borel_comparison.numerical.ordinary
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.integral_to_numerical_curve_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.integral_to_numerical_difference_torsion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.bulk_trr_stable_degree
import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_pairing_kernel
import HodgeAtoms.Nodes.Quantum.NumericalDegreeSeparation
import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward_public.properNumericalCurvePushforward
import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward.api.properNumericalCurvePushforward_numericalCurveClassOfMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.target.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.section_class_intro.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.analytic_manifold_orientation_fundamental_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.pairing_eq_singular_kronecker
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group_public.equivariantDivisorPairing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.homological_curve_degree.api
import HodgeAtoms.Nodes.«def».iritani.borel_point_cocharacter_generator.fixed_point_pushforward.kronecker_pushforward
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group_public.borelGeneratedCurveSubgroup.ordinary_apply.api
import SymplecticGeometry.AlgebraicTopology.Singular.Nullhomotopic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.integral_homology_map_iso
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_evaluation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_curve_classes.api.numericalCurveClassOfMap_mk

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.degree_two_character.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.degree_two_character_separates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.curve_stable.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.curve_numeric.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.curve_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.curve_vertical
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.master_ordinary_torsion

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward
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
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "L[" X ", " I "]" => LocalizedBorelLoopCohomology F[X, I] ℂ
local notation "Zc[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Blc[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "κ[" q "]" =>
  (MasterCurveCoordinate.finAddEquiv N₁[X.over]).symm
    (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q).val


/-- A continuous map `ℂ² ∖ 0 → ℂ³ ∖ 0` homogeneous of weight `k` for the diagonal actions:
polynomial components for `k ≥ 0`, conjugate components times a power of the norm for `k < 0`. -/
theorem exists_seidelVector_weighted (k : ℤ) :
    ∃ φ : C(SeidelVector, (Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ) : Type)),
      ∀ (s : ℂˣ) (v : SeidelVector), (φ (s • v)).val = ((s ^ k : ℂˣ) : ℂ) • (φ v).val := by
  by_cases hk : 0 ≤ k
  · -- polynomial case
    set n := k.toNat with hn
    have hkn : (n : ℤ) = k := Int.toNat_of_nonneg hk
    have hne : ∀ v : SeidelVector,
        ![v.val 0 ^ n, v.val 1 ^ n, (v.val 0 + v.val 1) ^ n] ≠ 0 := by
      intro v hv
      by_cases hn0 : n = 0
      · simp [hn0] at hv
      · have h0 : v.val 0 = 0 := by
          have h := congrFun hv 0
          simp only [Pi.zero_apply, Matrix.cons_val_zero] at h
          exact (pow_eq_zero_iff hn0).mp h
        have h1 : v.val 1 = 0 := by
          have h := congrFun hv 1
          simp only [Pi.zero_apply, Matrix.cons_val_one] at h
          exact (pow_eq_zero_iff hn0).mp h
        exact v.property (funext fun i => by fin_cases i <;> assumption)
    have hcont : Continuous (fun v : SeidelVector =>
        ![v.val 0 ^ n, v.val 1 ^ n, (v.val 0 + v.val 1) ^ n]) := by
      apply continuous_pi
      intro i
      fin_cases i
      · exact ((continuous_apply 0).comp continuous_subtypeVal).pow _
      · exact ((continuous_apply 1).comp continuous_subtypeVal).pow _
      · exact (((continuous_apply 0).comp continuous_subtypeVal).add
          ((continuous_apply 1).comp continuous_subtypeVal)).pow _
    refine ⟨⟨fun v => ⟨![v.val 0 ^ n, v.val 1 ^ n, (v.val 0 + v.val 1) ^ n], hne v⟩,
      Continuous.subtype_mk hcont _⟩, ?_⟩
    intro s v
    have hsk : ((s ^ k : ℂˣ) : ℂ) = (s : ℂ) ^ n := by
      rw [Units.val_zpow_eq_zpow_val, ← hkn, zpow_natCast]
    funext i
    fin_cases i <;> simp [hsk, seidelVector_smul_val, mul_pow, Pi.smul_apply, smul_eq_mul,
      ← mul_add]
  · -- conjugate case
    have hklt : k < 0 := by omega
    set m := k.natAbs with hm
    have hmpos : 0 < m := Int.natAbs_pos.mpr (ne_of_lt hklt)
    have hm_eq : (m : ℤ) = -k := by
      show ((k.natAbs : ℤ)) = -k
      omega
    have hk' : k = -(m : ℤ) := by omega
    have hNpos : ∀ v : SeidelVector, 0 < ∑ i : Fin 2, ‖v.val i‖ ^ 2 := by
      intro v
      have hex : ∃ i, v.val i ≠ 0 := by
        by_contra h
        push Not at h
        exact v.property (funext h)
      obtain ⟨i, hi⟩ := hex
      exact Finset.sum_pos' (fun j _ => sq_nonneg _)
        ⟨i, Finset.mem_univ i, pow_pos (norm_pos_iff.mpr hi) 2⟩
    have hNcont : Continuous (fun v : SeidelVector => ∑ i : Fin 2, ‖v.val i‖ ^ 2) := by
      have h : (fun v : SeidelVector => ∑ i : Fin 2, ‖v.val i‖ ^ 2) =
          fun v => ‖v.val 0‖ ^ 2 + ‖v.val 1‖ ^ 2 := funext fun v => Fin.sum_univ_two _
      rw [h]
      exact ((continuous_norm.comp ((continuous_apply 0).comp continuous_subtypeVal)).pow 2).add
        ((continuous_norm.comp ((continuous_apply 1).comp continuous_subtypeVal)).pow 2)
    have hNsmul : ∀ (s : ℂˣ) (v : SeidelVector),
        (∑ i : Fin 2, ‖(s • v).val i‖ ^ 2) = ‖(s : ℂ)‖ ^ 2 * ∑ i : Fin 2, ‖v.val i‖ ^ 2 := by
      intro s v
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [seidelVector_smul_val, norm_mul, mul_pow]
    have hne : ∀ v : SeidelVector,
        (((∑ i : Fin 2, ‖v.val i‖ ^ 2 : ℝ) : ℂ) ^ m)⁻¹ •
          ![((starRingEnd ℂ) (v.val 0)) ^ m, ((starRingEnd ℂ) (v.val 1)) ^ m,
            ((starRingEnd ℂ) (v.val 0) + (starRingEnd ℂ) (v.val 1)) ^ m] ≠ 0 := by
      intro v
      apply smul_ne_zero
      · exact inv_ne_zero (pow_ne_zero _ (by exact_mod_cast (ne_of_gt (hNpos v))))
      · intro hv
        by_cases h0 : v.val 0 = 0
        · have h1 : v.val 1 = 0 := by
            have h := congrFun hv 1
            simp only [Pi.zero_apply, Matrix.cons_val_one] at h
            have hc : (starRingEnd ℂ) (v.val 1) = 0 :=
              (pow_eq_zero_iff (ne_of_gt hmpos)).mp h
            exact (by simpa using congrArg (starRingEnd ℂ) hc)
          exact v.property (funext fun i => by fin_cases i <;> assumption)
        · have h := congrFun hv 0
          simp only [Pi.zero_apply, Matrix.cons_val_zero] at h
          have hc : (starRingEnd ℂ) (v.val 0) = 0 :=
            (pow_eq_zero_iff (ne_of_gt hmpos)).mp h
          exact h0 (by simpa using congrArg (starRingEnd ℂ) hc)
    have hcont2 : Continuous (fun v : SeidelVector =>
          ![((starRingEnd ℂ) (v.val 0)) ^ m, ((starRingEnd ℂ) (v.val 1)) ^ m,
            ((starRingEnd ℂ) (v.val 0) + (starRingEnd ℂ) (v.val 1)) ^ m]) := by
      apply continuous_pi
      intro i
      fin_cases i
      · exact (Complex.continuous_conj.comp
          ((continuous_apply 0).comp continuous_subtypeVal)).pow _
      · exact (Complex.continuous_conj.comp
          ((continuous_apply 1).comp continuous_subtypeVal)).pow _
      · exact ((Complex.continuous_conj.comp
          ((continuous_apply 0).comp continuous_subtypeVal)).add
          (Complex.continuous_conj.comp
            ((continuous_apply 1).comp continuous_subtypeVal))).pow _
    have hcont1 : Continuous (fun v : SeidelVector =>
        (((∑ i : Fin 2, ‖v.val i‖ ^ 2 : ℝ) : ℂ) ^ m)⁻¹) :=
      Continuous.inv₀ ((Complex.continuous_ofReal.comp hNcont).pow _)
        (fun v => pow_ne_zero _ (by exact_mod_cast (ne_of_gt (hNpos v))))
    have hcont : Continuous (fun v : SeidelVector =>
        (((∑ i : Fin 2, ‖v.val i‖ ^ 2 : ℝ) : ℂ) ^ m)⁻¹ •
          ![((starRingEnd ℂ) (v.val 0)) ^ m, ((starRingEnd ℂ) (v.val 1)) ^ m,
            ((starRingEnd ℂ) (v.val 0) + (starRingEnd ℂ) (v.val 1)) ^ m]) :=
      Continuous.smul hcont1 hcont2
    refine ⟨⟨fun v => ⟨(((∑ i : Fin 2, ‖v.val i‖ ^ 2 : ℝ) : ℂ) ^ m)⁻¹ •
      ![((starRingEnd ℂ) (v.val 0)) ^ m, ((starRingEnd ℂ) (v.val 1)) ^ m,
        ((starRingEnd ℂ) (v.val 0) + (starRingEnd ℂ) (v.val 1)) ^ m], hne v⟩,
      Continuous.subtype_mk hcont _⟩, ?_⟩
    intro s v
    have ha : (s : ℂ) ≠ 0 := Units.ne_zero s
    have hb : (starRingEnd ℂ) (s : ℂ) ≠ 0 := by
      intro h
      exact ha (by simpa using congrArg (starRingEnd ℂ) h)
    have ht : ((∑ i : Fin 2, ‖v.val i‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (hNpos v))
    have h1 : ((‖(s : ℂ)‖ ^ 2 : ℝ) : ℂ) = (s : ℂ) * (starRingEnd ℂ) (s : ℂ) := by
      rw [← Complex.normSq_eq_norm_sq]
      exact (Complex.mul_conj _).symm
    have hNsmul' : (∑ i : Fin 2, ‖(s : ℂ) * v.val i‖ ^ 2) =
        ‖(s : ℂ)‖ ^ 2 * ∑ i : Fin 2, ‖v.val i‖ ^ 2 := by
      rw [← hNsmul s v]
      exact Finset.sum_congr rfl fun i _ => by rw [seidelVector_smul_val]
    have hscalar : ((((∑ i : Fin 2, ‖(s : ℂ) * v.val i‖ ^ 2 : ℝ) : ℂ) ^ m)⁻¹) *
          ((starRingEnd ℂ) (s : ℂ)) ^ m
        = ((s ^ k : ℂˣ) : ℂ) * ((((∑ i : Fin 2, ‖v.val i‖ ^ 2 : ℝ) : ℂ) ^ m)⁻¹) := by
      rw [hNsmul', Complex.ofReal_mul, h1, mul_pow, mul_pow, hk',
        Units.val_zpow_eq_zpow_val, zpow_neg, zpow_natCast]
      field_simp
    funext i
    fin_cases i <;>
      simp only [ContinuousMap.coe_mk, Pi.smul_apply, smul_eq_mul]
    · show ((((∑ i : Fin 2, ‖(s : ℂ) * v.val i‖ ^ 2 : ℝ) : ℂ) ^ m)⁻¹) *
          (((starRingEnd ℂ) ((s : ℂ) * v.val 0)) ^ m) =
        ((s ^ k : ℂˣ) : ℂ) * ((((∑ i : Fin 2, ‖v.val i‖ ^ 2 : ℝ) : ℂ) ^ m)⁻¹ *
          ((starRingEnd ℂ) (v.val 0)) ^ m)
      rw [map_mul, mul_pow, ← mul_assoc, hscalar, mul_assoc]
    · show ((((∑ i : Fin 2, ‖(s : ℂ) * v.val i‖ ^ 2 : ℝ) : ℂ) ^ m)⁻¹) *
          (((starRingEnd ℂ) ((s : ℂ) * v.val 1)) ^ m) =
        ((s ^ k : ℂˣ) : ℂ) * ((((∑ i : Fin 2, ‖v.val i‖ ^ 2 : ℝ) : ℂ) ^ m)⁻¹ *
          ((starRingEnd ℂ) (v.val 1)) ^ m)
      rw [map_mul, mul_pow, ← mul_assoc, hscalar, mul_assoc]
    · show ((((∑ i : Fin 2, ‖(s : ℂ) * v.val i‖ ^ 2 : ℝ) : ℂ) ^ m)⁻¹) *
          (((starRingEnd ℂ) ((s : ℂ) * v.val 0) + (starRingEnd ℂ) ((s : ℂ) * v.val 1)) ^ m) =
        ((s ^ k : ℂˣ) : ℂ) * ((((∑ i : Fin 2, ‖v.val i‖ ^ 2 : ℝ) : ℂ) ^ m)⁻¹ *
          ((starRingEnd ℂ) (v.val 0) + (starRingEnd ℂ) (v.val 1)) ^ m)
      rw [map_mul, map_mul, ← mul_add, mul_pow, ← mul_assoc, hscalar, mul_assoc]


/-- Curve classes of the Seidel bundle of the master space have a degree over the base and a master
coordinate; together they determine the class, are additive, single out the section classes, and the
classes of degree zero over the base are the classes of a fibre. -/
@[blueprint "HodgeAtoms.seidelCurveCoordinate_exists"]
theorem seidelCurveCoordinate_exists (k : ℤ) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    let E := seidelVarietyOf k W[X, I] (masterTarget_action_coordinates g)
    let cl : MasterCurveCoordinate N₁[X.over] → EquivariantNumericalCurveGroup (W[X, I]).over :=
      fun d => (masterCurveCoordinates X.over I r hr hcodim g).symm d
    ∀ (j : (W[X, I]).over ⟶ E.variety.over)
      (_ : ∀ y, Point.map j y = E.points (seidelFibreZero k F[X, I] y)) [IsClosedImmersion j.left],
    ∃ c : effectiveNumericalCurveClasses E.variety.structureMap →+
        ℤ × MasterCurveCoordinate N₁[X.over],
      Function.Injective c ∧
      (∀ ε d, E.IsSectionClass ε (cl d) → c ε = (1, d)) ∧
      (∀ ε d, c ε = (1, d) → Nonempty (representedStableMapNumericalFiber E.variety ε) →
        E.IsSectionClass ε (cl d)) ∧
      (∀ e : D[X, I], c (numericalInclusionPushforward j.left (Over.w j) e) = (0, κ[e])) ∧
      ∀ ε, 0 ≤ (c ε).1 ∧
        ((c ε).1 = 0 → ∃ e : D[X, I], numericalInclusionPushforward j.left (Over.w j) e = ε) := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  obtain ⟨φ₀, hφ₀⟩ := exists_seidelVector_weighted k
  intro E cl' j hj instJ
  letI := ComplexPoint.secondCountableTopology E.variety.over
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
  let fundP : AlgebraicTopology.Singular.Homology ℤ (TopCat.of (ComplexPoint P₁)) 2 :=
    Classical.choose (integral_complex_fundamental_class 1 P₁)
  let x₀ : ComplexPoint P₁ := ComplexProjectiveSpace.projectivizationToComplexPoint
    (Projectivization.mk' ℂ seidelZeroVector)
  let clChart := chartAt (Fin 1 → ℂ) x₀
  have hx₀ : x₀ ∈ clChart.source := mem_chart_source _ _
  let relProj : AlgebraicTopology.Singular.Homology ℤ (TopCat.of (ComplexPoint P₁)) 2 →
      RelativeHomology ℤ (pointComplementPair x₀) 2 :=
    fun z => (relativeHomologyProjection ℤ (pointComplementPair x₀) 2).hom z
  let degOf : IntegralSingularHomology 2 (ComplexPoint E.variety.over) → ℤ := fun β =>
    Classical.choose ((chartLocalClass_zsmul_bijective 1 clChart x₀ hx₀).2
      (relProj (homologyMap ℤ 2 (TopCat.ofHom πmap)
        (IntegralKronecker.homologyComparison _ 2 β))))
  have hdegOf : ∀ β : IntegralSingularHomology 2 (ComplexPoint E.variety.over),
      relProj (homologyMap ℤ 2 (TopCat.ofHom πmap)
        (IntegralKronecker.homologyComparison _ 2 β)) =
      degOf β • chartLocalClass 1 clChart x₀ hx₀ := by
    intro β
    exact (Classical.choose_spec ((chartLocalClass_zsmul_bijective 1 clChart x₀ hx₀).2
      (relProj (homologyMap ℤ 2 (TopCat.ofHom πmap)
        (IntegralKronecker.homologyComparison _ 2 β))))).symm
  have hdegOf_inj : ∀ {a b : ℤ},
      a • chartLocalClass 1 clChart x₀ hx₀ = b • chartLocalClass 1 clChart x₀ hx₀ → a = b :=
    fun h => (chartLocalClass_zsmul_bijective 1 clChart x₀ hx₀).1 h
  have hfund : relProj fundP = chartLocalClass 1 clChart x₀ hx₀ :=
    (integral_complex_fundamental_class 1 P₁).choose_spec.1 x₀ clChart
      (IsManifold.chart_mem_maximalAtlas x₀) hx₀
  have hrel_add : ∀ a b, relProj (a + b) = relProj a + relProj b := fun a b => map_add _ _ _
  have hrel_sub : ∀ a b, relProj (a - b) = relProj a - relProj b := fun a b => map_sub _ _ _
  have hrel_zero : relProj 0 = 0 := map_zero _
  have hrel_zsmul : ∀ (n : ℤ) a, relProj (n • a) = n • relProj a :=
    fun n a => map_zsmul _ _ _
  have hdegOf_add : ∀ β β' : IntegralSingularHomology 2 (ComplexPoint E.variety.over),
      degOf (β + β') = degOf β + degOf β' := by
    intro β β'
    apply hdegOf_inj
    rw [add_zsmul, ← hdegOf (β + β'), ← hdegOf β, ← hdegOf β', map_add, map_add, ← hrel_add, ← map_add]
  have hdegOf_zero : degOf (0 : IntegralSingularHomology 2 (ComplexPoint E.variety.over)) = 0 := by
    apply hdegOf_inj
    rw [← hdegOf 0, map_zero, map_zero, hrel_zero, zero_zsmul]
  have hdegfund : ∀ β : IntegralSingularHomology 2 (ComplexPoint E.variety.over),
      homologyMap ℤ 2 (TopCat.ofHom πmap) (IntegralKronecker.homologyComparison _ 2 β) =
        fundP → degOf β = 1 := by
    intro β hβ
    apply hdegOf_inj
    rw [← hdegOf β, hβ, hfund, one_zsmul]
  have hex : ∀ ε : effectiveNumericalCurveClasses E.variety.structureMap,
      ∃ β : ↥(projectiveEffectiveCurveHomology E.variety.over),
        integralToNumericalCurveClass E.variety.over β = ε.val :=
    fun ε => integralToNumericalCurveClass_surjective E.variety.over ε.val ε.property
  choose βrep hβrep using hex

  let coords := masterCurveCoordinates X.over I r hr hcodim g
  let χ := fun ξ => (masterCurveDegreeTwoCharacter X I r hr hcodim g ξ).comp coords.toAddMonoidHom
  have extχ (x y : EquivariantNumericalCurveGroup (W[X, I]).over)
      (h : ∀ ξ, χ ξ x = χ ξ y) : x = y := by
    apply coords.injective
    by_contra hn
    obtain ⟨ξ,hξ⟩ := masterCurveDegreeTwoCharacter_separates X I r hr hcodim g
      (coords x - coords y) (sub_ne_zero.mpr hn)
    exact hξ (by rw [map_sub, sub_eq_zero]; exact h ξ)
  let B := borelApproximation F[X, I] 2
  let evalB := fun ξ : borelCohomology (ModuleCat.of ℂ ℂ) F[X, I] 2 =>
    ((B.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) ℂ 2 ξ).hom.toAddMonoidHom).comp
      (integralToComplexHomology B 2)
  let pushB := (homologyMap ℤ 2 (E.toBorel φ₀ hφ₀)).toAddMonoidHom.comp
    (IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint E.variety.over)) 2).toAddMonoidHom
  have hnumrep : ∀ β : ↥(projectiveEffectiveCurveHomology E.variety.over),
      ∃ b : EquivariantNumericalCurveGroup (W[X, I]).over,
        ∀ ξ, χ ξ b = evalB ξ (pushB β.val) := by
    intro β
    obtain ⟨z,hz,n,hn0,hn⟩ :=
      seidelNumericalBorelRepresentative X I r hr hcodim g k φ₀ hφ₀ E j hj β
    let H := homologyMap ℤ 2 (E.toBorel φ₀ hφ₀)
    refine ⟨QuotientAddGroup.mk ⟨H z,hz⟩, ?_⟩
    intro ξ
    refine (masterCurveDegreeTwoCharacter_mk X I r hr hcodim g ξ ⟨H z,hz⟩).trans ?_
    let u := IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint E.variety.over)) 2 β.val
    change evalB ξ (H z) = evalB ξ (H u)
    symm
    rw [← sub_eq_zero, ← map_sub, ← map_sub]
    have ht : n • evalB ξ (H (u - z)) = 0 := by
      rw [← map_nsmul, ← map_nsmul, show n • (u - z) = 0 from hn, map_zero, map_zero]
    exact (smul_eq_zero.mp ht).resolve_left hn0
  choose Φ hΦ using hnumrep
  have hindep : ∀ (β β' : ↥(projectiveEffectiveCurveHomology E.variety.over)),
      integralToNumericalCurveClass E.variety.over β =
        integralToNumericalCurveClass E.variety.over β' →
      degOf β.val = degOf β'.val ∧
      Φ β = Φ β' := by
    intro β β' h
    obtain ⟨n, hn0, hn⟩ :=
      integralToNumericalCurveClass_difference_torsion E.variety β β' h
    have hn' : (n : ℤ) • (β.val - β'.val) = (0 : IntegralSingularHomology 2
        (ComplexPoint E.variety.over)) := by exact_mod_cast hn
    have hrel0 : (n : ℤ) • (relProj (homologyMap ℤ 2 (TopCat.ofHom πmap)
          (IntegralKronecker.homologyComparison _ 2 β.val)) -
        relProj (homologyMap ℤ 2 (TopCat.ofHom πmap)
          (IntegralKronecker.homologyComparison _ 2 β'.val))) = 0 := by
      rw [← hrel_sub, ← map_sub, ← map_sub, ← hrel_zsmul, ← map_zsmul, ← map_zsmul, hn',
        map_zero, map_zero, hrel_zero]
    constructor
    · have h2 : (n : ℤ) • (degOf β.val • chartLocalClass 1 clChart x₀ hx₀ -
          degOf β'.val • chartLocalClass 1 clChart x₀ hx₀) = 0 := by
        rw [← hdegOf β.val, ← hdegOf β'.val]
        exact hrel0
      have h3 : ((n : ℤ) * (degOf β.val - degOf β'.val)) •
          chartLocalClass 1 clChart x₀ hx₀ = 0 := by
        rw [mul_zsmul, sub_zsmul]
        simp only [sub_eq_add_neg] at h2 ⊢
        exact h2
      have h4 : (n : ℤ) * (degOf β.val - degOf β'.val) = 0 :=
        hdegOf_inj (a := (n : ℤ) * (degOf β.val - degOf β'.val)) (b := 0) (by
          rw [h3, zero_zsmul])
      rcases mul_eq_zero.mp h4 with h | h
      · exact absurd h (by exact_mod_cast hn0)
      · exact sub_eq_zero.mp h
    · apply extχ
      intro ξ
      rw [hΦ, hΦ, ← sub_eq_zero, ← map_sub, ← map_sub]
      have ht : n • evalB ξ (pushB (β.val - β'.val)) = 0 := by
        rw [← map_nsmul, ← map_nsmul, hn, map_zero, map_zero]
      exact (smul_eq_zero.mp ht).resolve_left hn0
  let Φhom : effectiveNumericalCurveClasses E.variety.structureMap →+
      EquivariantNumericalCurveGroup (W[X, I]).over :=
  { toFun := fun ε => Φ (βrep ε)
    map_zero' := by
      rw [(hindep (βrep 0) 0 (by rw [hβrep, map_zero]; exact ZeroMemClass.coe_zero _)).2]
      apply extχ
      intro ξ
      rw [hΦ, ZeroMemClass.coe_zero, map_zero, map_zero]
      exact (χ ξ).map_zero.symm
    map_add' := by
      intro ε₁ ε₂
      have hnum : integralToNumericalCurveClass E.variety.over (βrep (ε₁ + ε₂)) =
          integralToNumericalCurveClass E.variety.over (βrep ε₁ + βrep ε₂) := by
        rw [hβrep, map_add, hβrep, hβrep]
        rfl
      rw [(hindep _ _ hnum).2]
      apply extχ
      intro ξ
      refine Eq.trans ?_ ((χ ξ).map_add _ _).symm
      rw [hΦ, hΦ, hΦ, AddSubmonoid.coe_add, map_add, map_add] }
  have hΦdef : ∀ ε : effectiveNumericalCurveClasses E.variety.structureMap, Φhom ε =
      Φ (βrep ε) := fun ε => rfl
  let degHom : effectiveNumericalCurveClasses E.variety.structureMap →+ ℤ :=
  { toFun := fun ε => degOf (βrep ε).val
    map_zero' := by
      have h0 : integralToNumericalCurveClass E.variety.over (βrep 0) =
          integralToNumericalCurveClass E.variety.over
            (0 : ↥(projectiveEffectiveCurveHomology E.variety.over)) := by
        rw [hβrep, map_zero]
        exact ZeroMemClass.coe_zero _
      have h := (hindep (βrep 0) 0 h0).1
      rw [h]
      exact hdegOf_zero
    map_add' := by
      intro ε₁ ε₂
      have hnum : integralToNumericalCurveClass E.variety.over (βrep (ε₁ + ε₂)) =
          integralToNumericalCurveClass E.variety.over (βrep ε₁ + βrep ε₂) := by
        rw [hβrep, map_add, hβrep, hβrep]
        rfl
      have h := (hindep _ _ hnum).1
      rw [h]
      exact hdegOf_add _ _ }
  have hgen : ∀ β : ↥(projectiveEffectiveCurveHomology E.variety.over),
      ∃ m : ℕ, homologyMap ℤ 2 (TopCat.ofHom πmap)
          (IntegralKronecker.homologyComparison _ 2 β.val) = (m : ℤ) • fundP ∧
        (m : ℤ) = degOf β.val := by
    intro β
    obtain ⟨m, hm⟩ := seidelProjectionEffectiveDegree X I g k β
    refine ⟨m, hm, hdegOf_inj ?_⟩
    rw [← hdegOf, hm, hrel_zsmul, hfund]
  have hpushmem : ∀ β : ↥(projectiveEffectiveCurveHomology (W[X, I]).over),
      IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (Point.continuousMap j)) β.val ∈
        projectiveEffectiveCurveHomology E.variety.over := by
    intro β
    obtain ⟨βv, hβv⟩ := β
    rw [projectiveEffectiveCurveHomology_def] at hβv
    induction hβv using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨C, hconn, hsmooth, hproj, f, c, hc, rfl⟩ := isOrientedProjectiveCurveImage_iff.mp hx
      have hpt : TopCat.ofHom (Point.continuousMap (f ≫ j)) =
          TopCat.ofHom (Point.continuousMap f) ≫ TopCat.ofHom (Point.continuousMap j) := by
        ext x
        rfl
      have hcomp : IntegralKronecker.integralHomologyMap 2
          (TopCat.ofHom (Point.continuousMap (f ≫ j)))
          ((IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint C)) 2).symm c) =
          IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (Point.continuousMap j))
            (IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (Point.continuousMap f))
              ((IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint C)) 2).symm c)) := by
        rw [hpt]
        exact congrFun (congrArg DFunLike.coe
          (IntegralKronecker.integralHomologyMap_comp (TopCat.ofHom (Point.continuousMap f))
            (TopCat.ofHom (Point.continuousMap j)))) _
      rw [projectiveEffectiveCurveHomology_def]
      apply AddSubmonoid.subset_closure
      rw [← hcomp]
      exact isOrientedProjectiveCurveImage_mk E.variety.over C hconn hsmooth hproj (f ≫ j) c hc
    | zero => simp
    | add x y hx hy ihx ihy =>
      have hx' : x ∈ projectiveEffectiveCurveHomology (W[X, I]).over := by
        rw [projectiveEffectiveCurveHomology_def]
        exact hx
      have hy' : y ∈ projectiveEffectiveCurveHomology (W[X, I]).over := by
        rw [projectiveEffectiveCurveHomology_def]
        exact hy
      rw [map_add]
      exact AddSubmonoid.add_mem _ (ihx hx') (ihy hy')
  have hcompat : ∀ β : ↥(projectiveEffectiveCurveHomology (W[X, I]).over),
      integralToNumericalCurveClass E.variety.over
          ⟨IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (Point.continuousMap j)) β.val,
            hpushmem β⟩ =
        properNumericalCurvePushforward j.left (Over.w j)
          (integralToNumericalCurveClass (W[X, I]).over β) := by
    intro β
    obtain ⟨βv, hβv⟩ := β
    rw [projectiveEffectiveCurveHomology_def] at hβv
    induction hβv using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨C, hconn, hsmooth, hproj, f, c, hc, rfl⟩ := isOrientedProjectiveCurveImage_iff.mp hx
      have hpt : TopCat.ofHom (Point.continuousMap (f ≫ j)) =
          TopCat.ofHom (Point.continuousMap f) ≫ TopCat.ofHom (Point.continuousMap j) := by
        ext x
        rfl
      have hcomp : IntegralKronecker.integralHomologyMap 2
          (TopCat.ofHom (Point.continuousMap (f ≫ j)))
          ((IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint C)) 2).symm c) =
          IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (Point.continuousMap j))
            (IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (Point.continuousMap f))
              ((IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint C)) 2).symm c)) := by
        rw [hpt]
        exact congrFun (congrArg DFunLike.coe
          (IntegralKronecker.integralHomologyMap_comp (TopCat.ofHom (Point.continuousMap f))
            (TopCat.ofHom (Point.continuousMap j)))) _
      have hx' : IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (Point.continuousMap f))
            ((IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint C)) 2).symm c) ∈
          projectiveEffectiveCurveHomology (W[X, I]).over := by
        rw [projectiveEffectiveCurveHomology_def]
        exact AddSubmonoid.subset_closure hx
      have hsub : (⟨IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (Point.continuousMap j))
            (IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (Point.continuousMap f))
              ((IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint C)) 2).symm c)),
            hpushmem ⟨_, hx'⟩⟩ :
            ↥(projectiveEffectiveCurveHomology E.variety.over)) =
          ⟨IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (Point.continuousMap (f ≫ j)))
            ((IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint C)) 2).symm c),
            hcomp.symm ▸ hpushmem ⟨_, hx'⟩⟩ :=
        Subtype.ext hcomp.symm
      haveI := hconn
      haveI := hsmooth
      haveI := hproj
      haveI : AlgebraicGeometry.IsNoetherian C.left :=
        TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType C.hom
      haveI : IsProper (f.left ≫ (W[X, I]).over.hom) := by
        rw [f.w]
        infer_instance
      haveI : IsProper f.left := IsProper.of_comp f.left (W[X, I]).over.hom
      rw [hsub, integralToNumericalCurveClass_apply_generator,
        integralToNumericalCurveClass_apply_generator,
        properNumericalCurvePushforward_numericalCurveClassOfMap,
        numericalCurveClassOfMap_mk, show (f ≫ j).left = f.left ≫ j.left from rfl,
        imageCycle_comp_over f j (Over.w j)]
      congr 1
      apply Subtype.ext
      rw [pushOneCycle_val]
      all_goals exact hc
    | zero =>
      have hz : (⟨IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (Point.continuousMap j))
            (0 : IntegralSingularHomology 2 (ComplexPoint (W[X, I]).over)), hpushmem ⟨0, AddSubmonoid.zero_mem _⟩⟩ :
            ↥(projectiveEffectiveCurveHomology E.variety.over)) = 0 :=
        Subtype.ext (map_zero _)
      have hz2 : (⟨0, AddSubmonoid.zero_mem _⟩ :
            ↥(projectiveEffectiveCurveHomology (W[X, I]).over)) = 0 :=
        Subtype.ext rfl
      rw [hz, hz2]
      simp
    | add x y hx hy ihx ihy =>
      have hx' : x ∈ projectiveEffectiveCurveHomology (W[X, I]).over := by
        rw [projectiveEffectiveCurveHomology_def]
        exact hx
      have hy' : y ∈ projectiveEffectiveCurveHomology (W[X, I]).over := by
        rw [projectiveEffectiveCurveHomology_def]
        exact hy
      have hsub : (⟨IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (Point.continuousMap j))
            (x + y), hpushmem ⟨x + y, AddSubmonoid.add_mem _ hx' hy'⟩⟩ :
            ↥(projectiveEffectiveCurveHomology E.variety.over)) =
          ⟨IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (Point.continuousMap j)) x,
            hpushmem ⟨x, hx'⟩⟩ +
          ⟨IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (Point.continuousMap j)) y,
            hpushmem ⟨y, hy'⟩⟩ :=
        Subtype.ext (map_add _ _ _)
      have hxy : (⟨x + y, AddSubmonoid.add_mem _ hx' hy'⟩ :
            ↥(projectiveEffectiveCurveHomology (W[X, I]).over)) =
          ⟨x, hx'⟩ + ⟨y, hy'⟩ :=
        Subtype.ext rfl
      rw [hsub, hxy, map_add, map_add, map_add, ihx hx', ihy hy']
  have hcoord : ∀ β : ↥(projectiveEffectiveCurveHomology (W[X, I]).over),
      masterCurveCoordinates X.over I r hr hcodim g
          (ordinaryEquivariantCurveClass (W[X, I]).over β) =
        κ[⟨integralToNumericalCurveClass (W[X, I]).over β,
          integralToNumericalCurveClass_mem_effective _ β⟩] := by
    intro β
    rw [← masterOrdinaryCurveClass_eq_ordinaryEquivariantCurveClass X I g]
    exact masterOrdinaryCurveClass_coords X I r hr hcodim g β
  have hclause4 : ∀ ε : effectiveNumericalCurveClasses E.variety.structureMap,
      degOf (βrep ε).val = 0 →
        ∃ e : D[X, I], numericalInclusionPushforward j.left (Over.w j) e = ε := by
    intro ε hε
    obtain ⟨m, hm, he⟩ := hgen (βrep ε)
    rw [he, hε, zero_zsmul] at hm
    obtain ⟨e, he⟩ := seidelVerticalEffectiveLift X I g k j hj (βrep ε) hm
    exact ⟨e, Subtype.ext (he.trans (hβrep ε))⟩
  have hΦof : ∀ (φ : C(SeidelVector, (Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ) : Type)))
      (hφ : ∀ (s : ℂˣ) (v : SeidelVector), (φ (s • v)).val = ((s ^ k : ℂˣ) : ℂ) • (φ v).val)
      (β : ↥(projectiveEffectiveCurveHomology E.variety.over))
      (hm : homologyMap ℤ 2 (E.toBorel φ hφ) (IntegralKronecker.homologyComparison _ 2 β.val) ∈
        borelGeneratedCurveSubgroup (W[X, I]).over),
      Φ β =
      QuotientAddGroup.mk ⟨homologyMap ℤ 2 (E.toBorel φ hφ)
          (IntegralKronecker.homologyComparison _ 2 β.val), hm⟩ := by
    intro φ hφ β hm
    apply extχ
    intro ξ
    rw [hΦ]
    refine Eq.trans ?_ (masterCurveDegreeTwoCharacter_mk X I r hr hcodim g ξ ⟨_,hm⟩).symm
    change (B.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) ℂ 2 ξ).hom
      (integralToComplexHomology B 2 (homologyMap ℤ 2 (E.toBorel φ₀ hφ₀)
        (IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint E.variety.over)) 2 β.val))) =
      (B.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) ℂ 2 ξ).hom
      (integralToComplexHomology B 2 (homologyMap ℤ 2 (E.toBorel φ hφ)
        (IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint E.variety.over)) 2 β.val)))
    let c := IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint E.variety.over)) 2 β.val
    refine (singularKronecker_integralToComplexHomology_naturality (E.toBorel φ₀ hφ₀) ξ c).symm.trans
      (Eq.trans ?_ (singularKronecker_integralToComplexHomology_naturality (E.toBorel φ hφ) ξ c))
    have step := E.toBorel_two_independent φ₀ φ hφ₀ hφ
    exact congrArg (fun u => ((TopCat.of (ComplexPoint E.variety.over)).singularKronecker
        (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) ℂ 2 u).hom
        (integralToComplexHomology (TopCat.of (ComplexPoint E.variety.over)) 2 c)) (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom step) ξ)
  have haction : IsRankOneTorusAction (W[X, I]) := masterTarget_action_coordinates g
  let jtop : TopCat.of (ComplexPoint (W[X, I]).over) ⟶
      TopCat.of (ComplexPoint E.variety.over) :=
    TopCat.ofHom (Point.continuousMap j)
  have hjtop : ∀ y, jtop y = E.points (seidelFibreZero k F[X, I] y) :=
    fun y => hj y
  refine ⟨AddMonoidHom.prod degHom
    ((masterCurveCoordinates X.over I r hr hcodim g).toAddMonoidHom.comp Φhom), ?_, ?_, ?_, ?_, ?_⟩
  · -- injective
    intro ε ε' h
    have hdeg : degHom ε = degHom ε' := congrArg Prod.fst h
    have hcoordε : (masterCurveCoordinates X.over I r hr hcodim g) (Φhom ε) =
        (masterCurveCoordinates X.over I r hr hcodim g) (Φhom ε') := congrArg Prod.snd h
    have hΦeq : Φhom ε = Φhom ε' :=
      (masterCurveCoordinates X.over I r hr hcodim g).injective hcoordε
    obtain ⟨m, hm, hmm⟩ := hgen (βrep ε)
    obtain ⟨m', hm', hm'm⟩ := hgen (βrep ε')
    have hmm' : m = m' := by
      have h1 : (m : ℤ) = (m' : ℤ) := by rw [hmm, hm'm]; exact hdeg
      exact_mod_cast h1
    subst hmm'
    apply Subtype.ext
    apply degreeOnNumericalQuotient_jointly_injective E.variety
    funext L
    obtain ⟨ξB, -, hbase⟩ := E.exists_borel_two_affine haction jtop hjtop
      (complexIntegralClass (TopCat.of (ComplexPoint E.variety.over)) 2
        (algebraicLineBundleFirstChernClass E.variety.over
          (TopologicalSpace.dim E.variety.scheme) L))
    obtain ⟨θ,hθ⟩ := hbase φ₀ hφ₀
    have hξ : evalB ξB (pushB (βrep ε).val) = evalB ξB (pushB (βrep ε').val) := by
      exact (hΦ (βrep ε) ξB).symm.trans ((congrArg (χ ξB) hΦeq).trans (hΦ (βrep ε') ξB))
    have hpair : ((TopCat.of (ComplexPoint E.variety.over)).singularKronecker
          (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) ℂ 2
          (complexIntegralClass (TopCat.of (ComplexPoint E.variety.over)) 2
            (algebraicLineBundleFirstChernClass E.variety.over
              (TopologicalSpace.dim E.variety.scheme) L))).hom
          (integralToComplexHomology _ 2
            (IntegralKronecker.homologyComparison _ 2 (βrep ε).val)) =
        ((TopCat.of (ComplexPoint E.variety.over)).singularKronecker
          (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) ℂ 2
          (complexIntegralClass (TopCat.of (ComplexPoint E.variety.over)) 2
            (algebraicLineBundleFirstChernClass E.variety.over
              (TopologicalSpace.dim E.variety.scheme) L))).hom
          (integralToComplexHomology _ 2
            (IntegralKronecker.homologyComparison _ 2 (βrep ε').val)) := by
      rw [hθ, map_add, ModuleCat.hom_add, LinearMap.add_apply, LinearMap.add_apply]
      refine congrArg₂ (· + ·) ?_ ?_
      · exact (singularKronecker_integralToComplexHomology_naturality (E.toBorel φ₀ hφ₀) ξB
          (IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint E.variety.over)) 2 (βrep ε).val)).trans
          (hξ.trans (singularKronecker_integralToComplexHomology_naturality (E.toBorel φ₀ hφ₀) ξB
            (IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint E.variety.over)) 2 (βrep ε').val)).symm)
      · refine (singularKronecker_integralToComplexHomology_naturality (TopCat.ofHom πmap) θ
          (IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint E.variety.over)) 2 (βrep ε).val)).trans
          (Eq.trans ?_ (singularKronecker_integralToComplexHomology_naturality (TopCat.ofHom πmap) θ
            (IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint E.variety.over)) 2 (βrep ε').val)).symm)
        exact congrArg (fun u => ((TopCat.of (ComplexPoint P₁)).singularKronecker
          (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) ℂ 2 θ).hom
          (integralToComplexHomology (TopCat.of (ComplexPoint P₁)) 2 u)) (hm.trans hm'.symm)
    have key : ∀ (ε₀ : effectiveNumericalCurveClasses E.variety.structureMap)
        (β : ↥(projectiveEffectiveCurveHomology E.variety.over)),
        integralToNumericalCurveClass E.variety.over β = ε₀.val →
        (degreeOnNumericalQuotient E.variety.structureMap L ε₀.val : ℂ) =
          ((TopCat.of (ComplexPoint E.variety.over)).singularKronecker
            (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) ℂ 2
            (complexIntegralClass (TopCat.of (ComplexPoint E.variety.over)) 2
              (algebraicLineBundleFirstChernClass E.variety.over
                (TopologicalSpace.dim E.variety.scheme) L))).hom
            (integralToComplexHomology _ 2
              (IntegralKronecker.homologyComparison _ 2 β.val)) := by
      intro ε₀ β hβ
      let Xtop := TopCat.of (ComplexPoint E.variety.over)
      let dd := TopologicalSpace.dim E.variety.over.left
      have hsm : SmoothOfRelativeDimension dd (E.variety.over.left ↘ Spec (CommRingCat.of ℂ)) :=
        inferInstanceAs (SmoothOfRelativeDimension dd E.variety.over.hom)
      let a := algebraicLineBundleFirstChernClass E.variety.over (TopologicalSpace.dim E.variety.scheme) L
      have hp : degreeOnNumericalQuotient E.variety.structureMap L ε₀.val =
          (Xtop.integralKronecker 2 ((Xtop.integralCohomologyEquiv 2).symm
            ((cochainModelComparison ℤ Xtop 2).hom a)))
            (IntegralKronecker.homologyComparison Xtop 2 β.val) := by
        show degreeOnNumericalQuotient E.variety.over.hom L ε₀.val = _
        rw [← hβ, ← homologicalCurveDegree_eq_degreeOnNumericalQuotient,
          homologicalCurveDegree_apply, NumericalDivisorClass.complexHomologyPairing_mk]
      have hbridge := singularKronecker_complexIntegralClass_integralToComplexHomology Xtop 2 a
        (IntegralKronecker.homologyComparison Xtop 2 β.val)
      have hp2 : (degreeOnNumericalQuotient E.variety.structureMap L ε₀.val : ℂ) =
          ((Xtop.integralKronecker 2 ((Xtop.integralCohomologyEquiv 2).symm
            ((cochainModelComparison ℤ Xtop 2).hom a)))
            (IntegralKronecker.homologyComparison Xtop 2 β.val) : ℂ) :=
        congrArg (Int.cast : ℤ → ℂ) hp
      show (degreeOnNumericalQuotient E.variety.structureMap L ε₀.val : ℂ) =
          (Xtop.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) ℂ 2
            (complexIntegralClass Xtop 2 a)).hom
            (integralToComplexHomology Xtop 2 (IntegralKronecker.homologyComparison Xtop 2 β.val))
      rw [hp2, hbridge, IntegralKronecker.pairing_eq_singularKronecker]
      rfl
    have k1 := key ε (βrep ε) (hβrep ε)
    have k2 := key ε' (βrep ε') (hβrep ε')
    exact_mod_cast k1.trans (hpair.trans k2.symm)
  · -- clause (1)
    intro ε d hsec
    obtain ⟨φ, hφ, β, hβ, hπ, hm, hsec_eq⟩ := (SeidelVariety.isSectionClass_iff E ε (cl' d)).mp hsec
    obtain ⟨n, F, hF⟩ := hβ
    have hβnum : integralToNumericalCurveClass E.variety.over
        ⟨β, stableMap_mem_projectiveEffectiveCurveHomology E.variety F⟩ = ε.val := by
      rw [integralToNumericalCurveClass_of_stableMap E.variety F]
      exact hF
    have hdeg1 : degHom ε = 1 := by
      have h1 : degOf β = 1 := hdegfund β hπ
      have h2 := (hindep (βrep ε) ⟨β, stableMap_mem_projectiveEffectiveCurveHomology E.variety F⟩
        (by rw [hβrep, hβnum])).1
      exact h2.trans h1
    have hΦ1 : Φhom ε = (masterCurveCoordinates X.over I r hr hcodim g).symm d := by
      have h2 := hΦof φ hφ ⟨β, stableMap_mem_projectiveEffectiveCurveHomology E.variety F⟩ hm
      have h3 := (hindep (βrep ε) ⟨β, stableMap_mem_projectiveEffectiveCurveHomology E.variety F⟩
        (by rw [hβrep, hβnum])).2
      rw [hΦdef]
      exact (h3.trans h2).trans hsec_eq
    apply Prod.ext
    · exact hdeg1
    · show (masterCurveCoordinates X.over I r hr hcodim g) (Φhom ε) = d
      rw [hΦ1, AddEquiv.apply_symm_apply]
  · -- clause (2)
    intro ε d hc hrep
    obtain ⟨⟨ε', β⟩, hc₀⟩ := hrep.some
    obtain ⟨hβmem, hεeq⟩ :=
      (mem_representedStableMapNumericalFiber E.variety ε (ε', β)).mp hc₀
    have hβmem' : β ∈ representedStableMapHomologyClasses E.variety.over ε := hεeq ▸ hβmem
    have hβmem0 := hβmem'
    obtain ⟨n, F, hF⟩ := hβmem0
    have hβnum : integralToNumericalCurveClass E.variety.over
        ⟨β, stableMap_mem_projectiveEffectiveCurveHomology E.variety F⟩ = ε.val := by
      rw [integralToNumericalCurveClass_of_stableMap E.variety F]
      exact hF
    have hdeg1 : degHom ε = 1 := congrArg Prod.fst hc
    have hΦd : Φhom ε = (masterCurveCoordinates X.over I r hr hcodim g).symm d := by
      have h2 : (masterCurveCoordinates X.over I r hr hcodim g) (Φhom ε) = d :=
        congrArg Prod.snd hc
      rw [← h2]
      exact (AddEquiv.symm_apply_apply _ _).symm
    have hπβ : homologyMap ℤ 2 (TopCat.ofHom πmap)
        (IntegralKronecker.homologyComparison _ 2 β) = fundP := by
      obtain ⟨m, hm, hmm⟩ := hgen ⟨β, stableMap_mem_projectiveEffectiveCurveHomology E.variety F⟩
      have hdegβ : degOf β = 1 := by
        have h2 := (hindep (βrep ε) ⟨β, stableMap_mem_projectiveEffectiveCurveHomology E.variety F⟩
          (by rw [hβrep, hβnum])).1
        rw [← h2]
        exact hdeg1
      have hm' : homologyMap ℤ 2 (TopCat.ofHom πmap)
          (IntegralKronecker.homologyComparison _ 2 β) = (m : ℤ) • fundP := hm
      rw [hm', hmm, hdegβ, one_zsmul]
    have hm := seidelStableCurveBorelMem E φ₀ hφ₀ F
    refine (SeidelVariety.isSectionClass_iff E ε
      ((masterCurveCoordinates X.over I r hr hcodim g).symm d)).mpr
      ⟨φ₀, hφ₀, β, hβmem', hπβ, hm, ?_⟩
    have h3 := (hindep (βrep ε) ⟨β, stableMap_mem_projectiveEffectiveCurveHomology E.variety F⟩
      (by rw [hβrep, hβnum])).2
    exact (hΦof φ₀ hφ₀ ⟨β, stableMap_mem_projectiveEffectiveCurveHomology E.variety F⟩ hm).symm.trans
      (h3.symm.trans hΦd)
  · -- clause (3)
    intro e
    obtain ⟨βe, hβe⟩ := integralToNumericalCurveClass_surjective (W[X, I]).over e.val e.property
    have hβjnum : integralToNumericalCurveClass E.variety.over
        ⟨IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (Point.continuousMap j)) βe.val,
          hpushmem βe⟩ = (numericalInclusionPushforward j.left (Over.w j) e).val := by
      rw [hcompat, hβe, HodgeAtoms.BlowupCoefficientRings.numericalInclusionPushforward_coe]
    apply Prod.ext
    · have h2 := (hindep (βrep (numericalInclusionPushforward j.left (Over.w j) e))
        ⟨IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (Point.continuousMap j)) βe.val,
          hpushmem βe⟩ (by rw [hβrep, hβjnum])).1
      have hconst : (TopCat.ofHom (Point.continuousMap j)) ≫ TopCat.ofHom πmap =
          TopCat.ofHom (ContinuousMap.const (ComplexPoint (W[X, I]).over) x₀) := by
        apply TopCat.ext
        intro y
        show πmap (Point.continuousMap j y) = x₀
        have hy : Point.continuousMap j y = E.points (seidelFibreZero k F[X, I] y) := hj y
        rw [hy]
        show ComplexProjectiveSpace.projectivizationToComplexPoint
            (seidelProjection k F[X, I] (E.points.symm (E.points (seidelFibreZero k F[X, I] y)))) = x₀
        simp only [x₀, Homeomorph.symm_apply_apply, seidelFibreZero_apply, seidelProjection_mk]
      have hπ0 : homologyMap ℤ 2 (TopCat.ofHom πmap)
          (IntegralKronecker.homologyComparison _ 2
            (IntegralKronecker.integralHomologyMap 2
              (TopCat.ofHom (Point.continuousMap j)) βe.val)) = 0 := by
        have hcomp : homologyMap ℤ 2
            ((TopCat.ofHom (Point.continuousMap j)) ≫ TopCat.ofHom πmap)
            (IntegralKronecker.homologyComparison _ 2 βe.val) =
            homologyMap ℤ 2 (TopCat.ofHom πmap)
              (homologyMap ℤ 2 (TopCat.ofHom (Point.continuousMap j))
                (IntegralKronecker.homologyComparison _ 2 βe.val)) :=
          congrFun (congrArg DFunLike.coe
            (AlgebraicTopology.Singular.homologyMap_comp ℤ 2
              (TopCat.ofHom (Point.continuousMap j)) (TopCat.ofHom πmap))) _
        rw [IntegralKronecker.homologyComparison_naturality, ← hcomp, hconst]
        have hconst0 : homologyMap ℤ 2
            (TopCat.ofHom (ContinuousMap.const (ComplexPoint (W[X, I]).over) x₀))
            (IntegralKronecker.homologyComparison _ 2 βe.val) = 0 := by
          unfold homologyMap
          rw [TauCeti.singularHomologyFunctor_map_const_eq_zero (ModuleCat.of ℤ ℤ) x₀
            (show 2 ≠ 0 by decide)]
          rfl
        exact hconst0
      have hdeg0 : degOf (IntegralKronecker.integralHomologyMap 2
          (TopCat.ofHom (Point.continuousMap j)) βe.val) = 0 := by
        apply hdegOf_inj (b := 0)
        rw [← hdegOf _, hπ0, hrel_zero, zero_zsmul]
      exact h2.trans hdeg0
    · have hΦ : Φhom (numericalInclusionPushforward j.left (Over.w j) e) =
          ordinaryEquivariantCurveClass (W[X, I]).over βe := by
        have h3 := (hindep (βrep (numericalInclusionPushforward j.left (Over.w j) e))
          ⟨IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (Point.continuousMap j)) βe.val,
            hpushmem βe⟩ (by rw [hβrep, hβjnum])).2
        rw [hΦdef, h3]
        have hfh : IntegralKronecker.integralHomologyMap 2
            ((TopCat.ofHom (Point.continuousMap j)) ≫ E.toBorel φ₀ hφ₀) =
            IntegralKronecker.integralHomologyMap 2
              (borelFibreInclusion (ComplexPoint (W[X, I]).over) 2) :=
          seidelFibreHomology E φ₀ hφ₀ jtop (Or.inl hjtop)
        have hfh' : IntegralKronecker.integralHomologyMap 2
            ((TopCat.ofHom (Point.continuousMap j)) ≫ E.toBorel φ₀ hφ₀) βe.val =
            IntegralKronecker.integralHomologyMap 2
              (borelFibreInclusion (ComplexPoint (W[X, I]).over) 2) βe.val :=
          congrFun (congrArg DFunLike.coe hfh) βe.val
        have h1 : homologyMap ℤ 2 (E.toBorel φ₀ hφ₀)
            (IntegralKronecker.homologyComparison _ 2
              (IntegralKronecker.integralHomologyMap 2
                (TopCat.ofHom (Point.continuousMap j)) βe.val)) =
            homologyMap ℤ 2 (borelFibreInclusion (ComplexPoint (W[X, I]).over) 2)
              (IntegralKronecker.homologyComparison _ 2 βe.val) := by
          rw [IntegralKronecker.homologyComparison_naturality]
          have hcomp : homologyMap ℤ 2
              ((TopCat.ofHom (Point.continuousMap j)) ≫ E.toBorel φ₀ hφ₀)
              (IntegralKronecker.homologyComparison _ 2 βe.val) =
              homologyMap ℤ 2 (E.toBorel φ₀ hφ₀)
                (homologyMap ℤ 2 (TopCat.ofHom (Point.continuousMap j))
                  (IntegralKronecker.homologyComparison _ 2 βe.val)) :=
            congrFun (congrArg DFunLike.coe
              (AlgebraicTopology.Singular.homologyMap_comp ℤ 2
                (TopCat.ofHom (Point.continuousMap j)) (E.toBorel φ₀ hφ₀))) _
          rw [← hcomp, ← IntegralKronecker.homologyComparison_naturality, hfh',
            IntegralKronecker.homologyComparison_naturality]
        obtain ⟨hc, hhc⟩ := ordinaryEquivariantCurveClass_mem_borelGenerated (W[X, I]).over βe
        refine (hΦof φ₀ hφ₀ ⟨_, hpushmem βe⟩ (h1.symm ▸ hc)).trans ?_
        exact (congrArg QuotientAddGroup.mk (Subtype.ext h1)).trans hhc
      show (masterCurveCoordinates X.over I r hr hcodim g)
          (Φhom (numericalInclusionPushforward j.left (Over.w j) e)) = κ[e]
      rw [hΦ, hcoord βe,
        show (⟨integralToNumericalCurveClass (W[X, I]).over βe,
          integralToNumericalCurveClass_mem_effective _ βe⟩ : D[X, I]) = e from
          Subtype.ext hβe]
  · -- clause (4)
    intro ε
    constructor
    · obtain ⟨m, -, hmm⟩ := hgen (βrep ε)
      have h1 : degHom ε = (m : ℤ) := hmm.symm
      show 0 ≤ degHom ε
      rw [h1]
      exact Int.natCast_nonneg m
    · intro hδε
      exact hclause4 ε hδε

end HodgeAtoms
