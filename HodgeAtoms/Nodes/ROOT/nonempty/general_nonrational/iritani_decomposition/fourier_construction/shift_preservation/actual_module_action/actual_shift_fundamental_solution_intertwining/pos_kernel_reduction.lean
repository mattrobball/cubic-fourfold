module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.kernel_reduction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.inverse_kernel_reduction
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.generation.shift_system
public import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor.normal_factor_units
public import HodgeAtoms.Nodes.«def».iritani.master_section_and_maximal_component
public import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinates.api
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.antidiagonal_zero
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.translate

import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.generation.shift_components
import HodgeAtoms.Nodes.«def».iritani.master_section_and_maximal_component.masterSectionClass.api
import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate.api

public noncomputable section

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

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Index" => {a : ℕ // 0 < a}

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIndex[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])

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
local notation "Zc[" X ", " I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Blc[" X ", " I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "D[" X ", " I "]" => effectiveNumericalCurveClasses (W[X, I]).structureMap
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

local notation "L[" X ", " I "]" => LocalizedBorelLoopCohomology F[X, I] ℂ
local notation "loop[" X ", " I "]" => BorelLoopCohomologyRing F[X, I] ℂ
local notation "Grading[" X ", " I "]" =>
  (⟨localizedBorelLoopDegree F[X, I] ℂ, localizedBorelLoopDegree_isInternal F[X, I] ℂ⟩ :
    TauCeti.InternalGrading ℂ L[X, I] ℤ)
local notation "Energy[" X ", " I ", " ω "]" =>
  (ampleCurveEnergy (W[X, I]).structureMap ω).comp (D[X, I]).subtype
local notation "C[" X ", " I ", " ω ", " degree "]" =>
  gradedNovikovBulkCompletion ℂ L[X, I] Grading[X, I] D[X, I] (novikovCurveDegree W[X, I])
    Energy[X, I, ω] degree
local notation "BulkMonomial[" degree "]" =>
  (({a : Index // Even (degree a)} →₀ ℕ) × Finset {a : Index // Odd (degree a)})
local notation "coeff[" X ", " I ", " ω ", " degree "]" =>
  gradedNovikovBulkCoeff ℂ L[X, I] Grading[X, I] D[X, I] (novikovCurveDegree W[X, I])
    Energy[X, I, ω] degree

/-! ### Rational shift composition at `k = +1`, in terms of translated coefficient families -/

/-- For `k = +1`, `masterRationalShiftComp` equals the sum of the three fixed-component shift
maps applied to the curve-translated coefficient family. -/
theorem masterRationalShiftComp_one_eq_translate
    (degree : Index → ℕ) (b_fib : D[X, I])
    (hb : masterEffectiveOrdinaryCoordinate X I r hr hcodim g b_fib =
      (⟨(0, ![0, 1, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over])) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∀ (v : D[X, I] → BulkMonomial[degree] → L[X, I])
      (q : D[X, I]) (m : BulkMonomial[degree]),
      masterRationalShiftComp X I r hr hcodim g degree 1 v q m =
        masterBulkShiftComponentX X I r hr hcodim g 1
            (curveTranslate (masterRationalInfinityLine X I r hr hcodim g) v q m) +
          masterBulkShiftComponentZ X I r hr hcodim g 1 (curveTranslate b_fib v q m) +
          masterBulkShiftComponentXt X I r hr hcodim g 1 (v q m) := by
  classical
  let := masterTargetMulAction g
  let := masterTarget_continuousSMul g
  intro v q m
  have hAtSelf : ∀ q0 : D[X, I],
      masterRationalShiftAt X I r hr hcodim g degree v
        (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q0) m = v q0 m := by
    intro q0
    rw [masterRationalShiftAt_apply]
    have hex : ∃ q' : D[X, I], masterEffectiveOrdinaryCoordinate X I r hr hcodim g q' =
        masterEffectiveOrdinaryCoordinate X I r hr hcodim g q0 := ⟨q0, rfl⟩
    exact (dite_eq_left hex).trans (congrArg (fun z => v z m)
      (masterEffectiveOrdinaryCoordinate_injective X I r hr hcodim g hex.choose_spec))
  have hAtSub : ∀ e : D[X, I],
      masterRationalShiftAt X I r hr hcodim g degree v
        (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q -
          masterEffectiveOrdinaryCoordinate X I r hr hcodim g e) m =
        curveTranslate e v q m := by
    intro e
    by_cases h : ∃ q', q' + e = q
    · obtain ⟨q', rfl⟩ := h
      rw [curveTranslate_add (fun x y z h => add_right_cancel h),
        masterEffectiveOrdinaryCoordinate_add, add_sub_cancel_right, hAtSelf]
    · rw [curveTranslate_eq_zero e v q m h, masterRationalShiftAt_apply]
      exact dite_eq_right fun ⟨q', hq'⟩ => h ⟨q',
        masterEffectiveOrdinaryCoordinate_injective X I r hr hcodim g
          (by rw [masterEffectiveOrdinaryCoordinate_add, hq', sub_add_cancel])⟩
  have hx : (⟨(0, ![1, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]) =
      masterEffectiveOrdinaryCoordinate X I r hr hcodim g
        (masterRationalInfinityLine X I r hr hcodim g) :=
    Subtype.ext (masterRationalInfinityLine_coord X I r hr hcodim g).symm
  have h0 : masterEffectiveOrdinaryCoordinate X I r hr hcodim g q +
      (⟨(0, ![min 0 1, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]) =
      masterEffectiveOrdinaryCoordinate X I r hr hcodim g q := by
    have hz : (⟨(0, ![min 0 1, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]) = 0 :=
      Subtype.ext (Prod.ext rfl (funext fun i => by fin_cases i <;> rfl))
    rw [hz, add_zero]
  rw [masterRationalShiftComp_apply]
  dsimp only
  rw [h0, hx, ← hb, hAtSub (masterRationalInfinityLine X I r hr hcodim g), hAtSub b_fib, hAtSelf q]

/-! ### Unit translations of the positive-generator section factors by `+1` -/

/-- On the `X` fixed component, translating the `b = 1` section factor `(Xf 0 * Xf (-1))⁻¹` by
`1` equals the `X` Chern multiplier at `1` times the inverse `X` Euler unit. -/
theorem seidelPosSectionFactor_translate_X
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData) [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)] (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI : MulAction ℂˣ (ComplexPoint X) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
    letI : ContinuousSMul ℂˣ (ComplexPoint X) := trivialTorusAction_continuousSMul (ComplexPoint X)
    let Xf := seidelNormalFactorXUnit X I r hr hcodim g
    localizedBorelTranslate (ComplexPoint X) (fun _ _ => rfl) 1 (((Xf 0 * Xf (-1))⁻¹).1.1) =
      (iritaniChernMultiplier
        (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint X) ℂ))
        Xf 1).1.1 * ((Xf 0)⁻¹).1.1 := by
  let : MulAction ℂˣ (ComplexPoint X) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
  let : ContinuousSMul ℂˣ (ComplexPoint X) := trivialTorusAction_continuousSMul (ComplexPoint X)
  let Xf := seidelNormalFactorXUnit X I r hr hcodim g
  let Tr := localizedBorelTranslate (ComplexPoint X) (fun _ _ => rfl) 1
  have hXf_val : ∀ c : ℤ, (Xf c).1.1 = masterNormalFactorX X c := fun c => by
    dsimp only [Xf]
    rw [seidelNormalFactorXUnit_def]
    exact congrArg Subtype.val (IsUnit.unit_spec _)
  have hXf_tr : ∀ c : ℤ, Tr (Xf c).1.1 = (Xf (c + 1)).1.1 := fun c => by
    rw [hXf_val, hXf_val]
    simpa [Tr] using (masterNormalFactors_translate X I g 1 c).1
  have hprod_tr : Tr (Xf 0 * Xf (-1)).1.1 = (Xf 1 * Xf 0).1.1 := by
    change Tr ((Xf 0).1.1 * (Xf (-1)).1.1) = (Xf 1).1.1 * (Xf 0).1.1
    rw [map_mul, hXf_tr 0, hXf_tr (-1)]
    norm_num
  have hinv_tr : Tr (((Xf 0 * Xf (-1))⁻¹).1.1) = ((Xf 1 * Xf 0)⁻¹).1.1 := by
    have hmul : Tr (((Xf 0 * Xf (-1))⁻¹).1.1) * (Xf 1 * Xf 0).1.1 = 1 := by
      rw [← hprod_tr, ← map_mul]
      have h1 : (((Xf 0 * Xf (-1))⁻¹).1.1) * (Xf 0 * Xf (-1)).1.1 = 1 :=
        congrArg (fun u : (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint X) ℂ))ˣ =>
          u.1.1) (inv_mul_cancel (Xf 0 * Xf (-1)))
      rw [h1, map_one]
    have h2 : (Xf 1 * Xf 0).1.1 * ((Xf 1 * Xf 0)⁻¹).1.1 = 1 :=
      congrArg (fun u : (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint X) ℂ))ˣ =>
        u.1.1) (mul_inv_cancel (Xf 1 * Xf 0))
    calc Tr (((Xf 0 * Xf (-1))⁻¹).1.1)
        = Tr (((Xf 0 * Xf (-1))⁻¹).1.1) * 1 := (mul_one _).symm
      _ = Tr (((Xf 0 * Xf (-1))⁻¹).1.1) * ((Xf 1 * Xf 0).1.1 * ((Xf 1 * Xf 0)⁻¹).1.1) := by
          rw [h2]
      _ = (Tr (((Xf 0 * Xf (-1))⁻¹).1.1) * (Xf 1 * Xf 0).1.1) * ((Xf 1 * Xf 0)⁻¹).1.1 := by
          rw [mul_assoc]
      _ = ((Xf 1 * Xf 0)⁻¹).1.1 := by rw [hmul, one_mul]
  have hgoal : Tr (((Xf 0 * Xf (-1))⁻¹).1.1) =
      (iritaniChernMultiplier
        (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint X) ℂ))
        Xf 1).1.1 * ((Xf 0)⁻¹).1.1 := by
    rw [hinv_tr, iritaniChernMultiplier_one]
    have hcomm {B : Type} [Ring B] (a b : (Subring.center B)ˣ) :
        ((a * b)⁻¹).1.1 = (a⁻¹).1.1 * (b⁻¹).1.1 := by
      have h : a⁻¹ * b⁻¹ = (a * b)⁻¹ := by
        apply eq_inv_of_mul_eq_one_right
        have ha : a * a⁻¹ = 1 := mul_inv_cancel a
        have hb : b * b⁻¹ = 1 := mul_inv_cancel b
        calc (a * b) * (a⁻¹ * b⁻¹)
            = (a * a⁻¹) * (b * b⁻¹) := by ac_rfl
          _ = 1 * 1 := by rw [ha, hb]
          _ = 1 := one_mul 1
      exact congrArg (fun u : (Subring.center B)ˣ => u.1.1) h.symm
    exact hcomm (Xf 1) (Xf 0)
  exact hgoal

/-- On the `Z` fixed component, translating the `b = 1` section factor `(Zn 0 * Zn (-1))⁻¹` by
`1` equals the product of the `Z` Chern multipliers at `(1, -1)` times the inverse `Z` Euler
unit `(Zn 0 * Zp 0)⁻¹`. -/
theorem seidelPosSectionFactor_translate_Z
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData) [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)] (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI : MulAction ℂˣ (ComplexPoint Zc[X, I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Zc[X, I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Zc[X, I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Zc[X, I])
    let Zn := seidelNormalFactorZNegUnit X I r hr hcodim g
    let Zp := seidelNormalFactorZPosUnit X I r hr hcodim g
    localizedBorelTranslate (ComplexPoint Zc[X, I]) (fun _ _ => rfl) 1 (((Zn 0 * Zn (-1))⁻¹).1.1) =
      ((iritaniChernMultiplier
        (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Zc[X, I]) ℂ))
        Zn 1).1.1 *
      (iritaniChernMultiplier
        (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Zc[X, I]) ℂ))
        Zp (-1)).1.1) *
        ((Zn 0 * Zp 0)⁻¹).1.1 := by
  let : MulAction ℂˣ (ComplexPoint Zc[X, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Zc[X, I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Zc[X, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Zc[X, I])
  let Zn := seidelNormalFactorZNegUnit X I r hr hcodim g
  let Zp := seidelNormalFactorZPosUnit X I r hr hcodim g
  let Tr := localizedBorelTranslate (ComplexPoint Zc[X, I]) (fun _ _ => rfl) 1
  have hZn_tr : ∀ c : ℤ, Tr (Zn c).1.1 = (Zn (c + 1)).1.1 := fun c => by
    have h1 := congrArg Subtype.val
      (IsUnit.unit_spec (masterNormalFactors_central_and_isUnit X I r hr hcodim g c).2.1.choose_spec)
    have h2 := congrArg Subtype.val
      (IsUnit.unit_spec
        (masterNormalFactors_central_and_isUnit X I r hr hcodim g (c + 1)).2.1.choose_spec)
    dsimp only [Zn]
    rw [seidelNormalFactorZNegUnit_def, seidelNormalFactorZNegUnit_def, h1, h2]
    simpa [Tr] using (masterNormalFactors_translate X I g 1 c).2.2.1 _ _
  have hprod_tr : Tr (Zn 0 * Zn (-1)).1.1 = (Zn 1 * Zn 0).1.1 := by
    change Tr ((Zn 0).1.1 * (Zn (-1)).1.1) = (Zn 1).1.1 * (Zn 0).1.1
    rw [map_mul, hZn_tr 0, hZn_tr (-1)]
    norm_num
  have hinv_tr : Tr (((Zn 0 * Zn (-1))⁻¹).1.1) = ((Zn 1 * Zn 0)⁻¹).1.1 := by
    have hmul : Tr (((Zn 0 * Zn (-1))⁻¹).1.1) * (Zn 1 * Zn 0).1.1 = 1 := by
      rw [← hprod_tr, ← map_mul]
      have h1 : (((Zn 0 * Zn (-1))⁻¹).1.1) * (Zn 0 * Zn (-1)).1.1 = 1 :=
        congrArg (fun u : (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Zc[X, I]) ℂ))ˣ =>
          u.1.1) (inv_mul_cancel (Zn 0 * Zn (-1)))
      rw [h1, map_one]
    have h2 : (Zn 1 * Zn 0).1.1 * ((Zn 1 * Zn 0)⁻¹).1.1 = 1 :=
      congrArg (fun u : (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Zc[X, I]) ℂ))ˣ =>
        u.1.1) (mul_inv_cancel (Zn 1 * Zn 0))
    calc Tr (((Zn 0 * Zn (-1))⁻¹).1.1)
        = Tr (((Zn 0 * Zn (-1))⁻¹).1.1) * 1 := (mul_one _).symm
      _ = Tr (((Zn 0 * Zn (-1))⁻¹).1.1) * ((Zn 1 * Zn 0).1.1 * ((Zn 1 * Zn 0)⁻¹).1.1) := by
          rw [h2]
      _ = (Tr (((Zn 0 * Zn (-1))⁻¹).1.1) * (Zn 1 * Zn 0).1.1) * ((Zn 1 * Zn 0)⁻¹).1.1 := by
          rw [mul_assoc]
      _ = ((Zn 1 * Zn 0)⁻¹).1.1 := by rw [hmul, one_mul]
  have hgoal : Tr (((Zn 0 * Zn (-1))⁻¹).1.1) =
      ((iritaniChernMultiplier
        (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Zc[X, I]) ℂ))
        Zn 1).1.1 *
      (iritaniChernMultiplier
        (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Zc[X, I]) ℂ))
        Zp (-1)).1.1) *
        ((Zn 0 * Zp 0)⁻¹).1.1 := by
    rw [hinv_tr, iritaniChernMultiplier_one, iritaniChernMultiplier_neg_one]
    have hcomm {B : Type} [Ring B] (a b c : (Subring.center B)ˣ) :
        ((a * b)⁻¹).1.1 = ((a⁻¹).1.1 * c.1.1) * ((b * c)⁻¹).1.1 := by
      have h : (a⁻¹ * c) * (b * c)⁻¹ = (a * b)⁻¹ := by
        apply eq_inv_of_mul_eq_one_right
        have ha : a * a⁻¹ = 1 := mul_inv_cancel a
        have hbc : (b * c) * (b * c)⁻¹ = 1 := mul_inv_cancel (b * c)
        calc (a * b) * ((a⁻¹ * c) * (b * c)⁻¹)
            = (a * a⁻¹) * ((b * c) * (b * c)⁻¹) := by ac_rfl
          _ = 1 * 1 := by rw [ha, hbc]
          _ = 1 := one_mul 1
      exact congrArg (fun u : (Subring.center B)ˣ => u.1.1) h.symm
    exact hcomm (Zn 1) (Zn 0) (Zp 0)
  exact hgoal

/-- On the strict-transform component `Xt`, translating the `b = 1` section factor `1` by `1`
equals the `Xt` Chern multiplier at `-1` times the inverse `Xt` Euler unit. -/
theorem seidelPosSectionFactor_translate_Xt
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData) [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)] (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI : MulAction ℂˣ (ComplexPoint Blc[X, I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Blc[X, I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Blc[X, I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Blc[X, I])
    let Tf := seidelNormalFactorXtUnit X I r hr hcodim g
    localizedBorelTranslate (ComplexPoint Blc[X, I]) (fun _ _ => rfl) 1 1 =
      (iritaniChernMultiplier
        (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Blc[X, I]) ℂ))
        Tf (-1)).1.1 * ((Tf 0)⁻¹).1.1 := by
  let : MulAction ℂˣ (ComplexPoint Blc[X, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Blc[X, I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Blc[X, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Blc[X, I])
  let Tf := seidelNormalFactorXtUnit X I r hr hcodim g
  have hgoal : localizedBorelTranslate (ComplexPoint Blc[X, I]) (fun _ _ => rfl) 1 1 =
      (iritaniChernMultiplier
        (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Blc[X, I]) ℂ))
        Tf (-1)).1.1 * ((Tf 0)⁻¹).1.1 := by
    rw [map_one, iritaniChernMultiplier_neg_one]
    exact (congrArg (fun u : (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Blc[X, I]) ℂ))ˣ =>
      u.1.1) (mul_inv_cancel (Tf 0))).symm
  exact hgoal

/-! ### Curve-offset matches for `k = +1`, where `d` is the coordinate of `q` and
`δ_X = x`, `δ_Z = y`, `δ_Xt = 0` -/

/-- Curve-offset match on the `X` component for `b = 1`: `coord d1 + coord d2 = coord q - δ_X`
iff `(d1 + t) + d2 = q`, where `t` is the infinity line (`c(t) = x`) and
`δ_X = ((0, 0, 0, 1) + σ_X(-1))`. -/
theorem seidelPosCoordMatch_X (q d1 d2 : D[X, I]) :
    let coord (d : D[X, I]) : MasterCurveCoordinate N₁[X.over] :=
      (MasterCurveCoordinate.finAddEquiv N₁[X.over]).symm
        (masterEffectiveOrdinaryCoordinate X I r hr hcodim g d).val
    let δ₀ : MasterCurveCoordinate N₁[X.over] :=
      MasterCurveCoordinate.mk 0 0 0 1 + masterSectionClass .X (-1)
    coord d1 + coord d2 = coord q - δ₀ ↔
      (d1 + masterRationalInfinityLine X I r hr hcodim g) + d2 = q := by
  dsimp only
  let e := MasterCurveCoordinate.finAddEquiv N₁[X.over]
  have hiff : e.symm (masterEffectiveOrdinaryCoordinate X I r hr hcodim g d1).val +
        e.symm (masterEffectiveOrdinaryCoordinate X I r hr hcodim g d2).val =
      e.symm (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q).val -
        (MasterCurveCoordinate.mk 0 0 0 1 + masterSectionClass .X (-1)) ↔
      (masterEffectiveOrdinaryCoordinate X I r hr hcodim g
        ((d1 + masterRationalInfinityLine X I r hr hcodim g) + d2)).val =
        (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q).val := by
    rw [← e.injective.eq_iff, map_add, map_sub, map_add,
      e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply,
      masterSectionClass_X,
      MasterCurveCoordinate.finAddEquiv_apply, MasterCurveCoordinate.finAddEquiv_apply,
      neg_neg]
    have hshift : ((0 : N₁[X.over]), ![(0 : ℤ), 0, 1]) + ((0 : N₁[X.over]), ![(1 : ℤ), 0, -1]) =
        (masterEffectiveOrdinaryCoordinate X I r hr hcodim g
          (masterRationalInfinityLine X I r hr hcodim g)).val := by
      rw [masterRationalInfinityLine_coord X I r hr hcodim g]
      apply Prod.ext
      · simp
      · funext i
        fin_cases i <;> rfl
    rw [hshift, eq_sub_iff_add_eq]
    have hadd : (masterEffectiveOrdinaryCoordinate X I r hr hcodim g d1).val +
        (masterEffectiveOrdinaryCoordinate X I r hr hcodim g d2).val +
        (masterEffectiveOrdinaryCoordinate X I r hr hcodim g
          (masterRationalInfinityLine X I r hr hcodim g)).val =
        (masterEffectiveOrdinaryCoordinate X I r hr hcodim g
          ((d1 + masterRationalInfinityLine X I r hr hcodim g) + d2)).val := by
      rw [masterEffectiveOrdinaryCoordinate_add X I r hr hcodim g
          (d1 + masterRationalInfinityLine X I r hr hcodim g) d2,
        masterEffectiveOrdinaryCoordinate_add X I r hr hcodim g d1
          (masterRationalInfinityLine X I r hr hcodim g)]
      show (masterEffectiveOrdinaryCoordinate X I r hr hcodim g d1).val +
          (masterEffectiveOrdinaryCoordinate X I r hr hcodim g d2).val +
          (masterEffectiveOrdinaryCoordinate X I r hr hcodim g
            (masterRationalInfinityLine X I r hr hcodim g)).val =
        (masterEffectiveOrdinaryCoordinate X I r hr hcodim g d1).val +
          (masterEffectiveOrdinaryCoordinate X I r hr hcodim g
            (masterRationalInfinityLine X I r hr hcodim g)).val +
          (masterEffectiveOrdinaryCoordinate X I r hr hcodim g d2).val
      exact add_right_comm _ _ _
    rw [hadd]
  exact hiff.trans ⟨fun h => masterEffectiveOrdinaryCoordinate_injective X I r hr hcodim g
    (Subtype.ext h), fun h => by rw [h]⟩

/-- Curve-offset match on the `Z` component for `b = 1`: `coord d1 + coord d2 = coord q - δ_Z`
iff `(d1 + b_fib) + d2 = q`, where `b_fib` is an effective class with coordinate `y` and
`δ_Z = ((0, 0, 0, 1) + σ_Z(-1))`. -/
theorem seidelPosCoordMatch_Z (b_fib : D[X, I])
    (hb : masterEffectiveOrdinaryCoordinate X I r hr hcodim g b_fib =
      (⟨(0, ![0, 1, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]))
    (q d1 d2 : D[X, I]) :
    let coord (d : D[X, I]) : MasterCurveCoordinate N₁[X.over] :=
      (MasterCurveCoordinate.finAddEquiv N₁[X.over]).symm
        (masterEffectiveOrdinaryCoordinate X I r hr hcodim g d).val
    let δ₁ : MasterCurveCoordinate N₁[X.over] :=
      MasterCurveCoordinate.mk 0 0 0 1 + masterSectionClass .Z (-1)
    coord d1 + coord d2 = coord q - δ₁ ↔ (d1 + b_fib) + d2 = q := by
  dsimp only
  let e := MasterCurveCoordinate.finAddEquiv N₁[X.over]
  have hiff : e.symm (masterEffectiveOrdinaryCoordinate X I r hr hcodim g d1).val +
        e.symm (masterEffectiveOrdinaryCoordinate X I r hr hcodim g d2).val =
      e.symm (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q).val -
        (MasterCurveCoordinate.mk 0 0 0 1 + masterSectionClass .Z (-1)) ↔
      (masterEffectiveOrdinaryCoordinate X I r hr hcodim g ((d1 + b_fib) + d2)).val =
        (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q).val := by
    rw [← e.injective.eq_iff, map_add, map_sub, map_add,
      e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply,
      masterSectionClass_Z,
      MasterCurveCoordinate.finAddEquiv_apply, MasterCurveCoordinate.finAddEquiv_apply,
      neg_neg]
    have hshift : ((0 : N₁[X.over]), ![(0 : ℤ), 0, 1]) + ((0 : N₁[X.over]), ![(0 : ℤ), 1, -1]) =
        (masterEffectiveOrdinaryCoordinate X I r hr hcodim g b_fib).val := by
      rw [hb]
      apply Prod.ext
      · simp
      · funext i
        fin_cases i <;> rfl
    rw [hshift, eq_sub_iff_add_eq]
    have hadd : (masterEffectiveOrdinaryCoordinate X I r hr hcodim g d1).val +
        (masterEffectiveOrdinaryCoordinate X I r hr hcodim g d2).val +
        (masterEffectiveOrdinaryCoordinate X I r hr hcodim g b_fib).val =
        (masterEffectiveOrdinaryCoordinate X I r hr hcodim g ((d1 + b_fib) + d2)).val := by
      rw [masterEffectiveOrdinaryCoordinate_add X I r hr hcodim g (d1 + b_fib) d2,
        masterEffectiveOrdinaryCoordinate_add X I r hr hcodim g d1 b_fib]
      show (masterEffectiveOrdinaryCoordinate X I r hr hcodim g d1).val +
          (masterEffectiveOrdinaryCoordinate X I r hr hcodim g d2).val +
          (masterEffectiveOrdinaryCoordinate X I r hr hcodim g b_fib).val =
        (masterEffectiveOrdinaryCoordinate X I r hr hcodim g d1).val +
          (masterEffectiveOrdinaryCoordinate X I r hr hcodim g b_fib).val +
          (masterEffectiveOrdinaryCoordinate X I r hr hcodim g d2).val
      exact add_right_comm _ _ _
    rw [hadd]
  exact hiff.trans ⟨fun h => masterEffectiveOrdinaryCoordinate_injective X I r hr hcodim g
    (Subtype.ext h), fun h => by rw [h]⟩

/-- Curve-offset match on the strict-transform component `Xt` for `b = 1`:
`coord d1 + coord d2 = coord q - δ_Xt` iff `d1 + d2 = q`, where
`δ_Xt = ((0, 0, 0, 1) + σ_Xt(-1)) = 0`. -/
theorem seidelPosCoordMatch_Xt (q d1 d2 : D[X, I]) :
    let coord (d : D[X, I]) : MasterCurveCoordinate N₁[X.over] :=
      (MasterCurveCoordinate.finAddEquiv N₁[X.over]).symm
        (masterEffectiveOrdinaryCoordinate X I r hr hcodim g d).val
    let δ₂ : MasterCurveCoordinate N₁[X.over] :=
      MasterCurveCoordinate.mk 0 0 0 1 + masterSectionClass .Xt (-1)
    coord d1 + coord d2 = coord q - δ₂ ↔ d1 + d2 = q := by
  dsimp only
  let e := MasterCurveCoordinate.finAddEquiv N₁[X.over]
  have hiff : e.symm (masterEffectiveOrdinaryCoordinate X I r hr hcodim g d1).val +
        e.symm (masterEffectiveOrdinaryCoordinate X I r hr hcodim g d2).val =
      e.symm (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q).val -
        (MasterCurveCoordinate.mk 0 0 0 1 + masterSectionClass .Xt (-1)) ↔
      (masterEffectiveOrdinaryCoordinate X I r hr hcodim g (d1 + d2)).val =
        (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q).val := by
    rw [← e.injective.eq_iff, map_add, map_sub, map_add,
      e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply,
      masterSectionClass_Xt,
      MasterCurveCoordinate.finAddEquiv_apply, MasterCurveCoordinate.finAddEquiv_apply]
    have hzero : ((0 : N₁[X.over]), ![(0 : ℤ), 0, 1]) + ((0 : N₁[X.over]), ![(0 : ℤ), 0, -1]) =
        (0 : N₁[X.over] × (Fin 3 → ℤ)) := by
      apply Prod.ext
      · simp
      · funext i
        fin_cases i <;> rfl
    have hadd : (masterEffectiveOrdinaryCoordinate X I r hr hcodim g d1).val +
        (masterEffectiveOrdinaryCoordinate X I r hr hcodim g d2).val =
        (masterEffectiveOrdinaryCoordinate X I r hr hcodim g (d1 + d2)).val := by
      rw [masterEffectiveOrdinaryCoordinate_add]
      rfl
    rw [hzero, sub_zero, hadd]
  exact hiff.trans ⟨fun h => masterEffectiveOrdinaryCoordinate_injective X I r hr hcodim g
    (Subtype.ext h), fun h => by rw [h]⟩

end HodgeAtoms
