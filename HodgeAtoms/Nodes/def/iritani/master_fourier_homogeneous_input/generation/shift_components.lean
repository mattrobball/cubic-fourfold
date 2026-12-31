module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_shift
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_operator
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.generation.shift_system
import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_shift.api
import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate.api

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped MonObj Classical TensorProduct

namespace HodgeAtoms

set_option quotPrecheck false

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Index" => {a : ℕ // 0 < a}

local notation "BulkMonomial[" degree "]" =>
  (({a : Index // Even (degree a)} →₀ ℕ) × Finset {a : Index // Odd (degree a)})

/-- The coefficients of the fundamental solution applied to a series are the signed convolution of
its coefficients with the coefficients of the fundamental solution. -/
theorem equivariantFundamentalSolutionEquiv_coeff_eq_convolution
    (Y : SmoothProjectiveComplexVariety)
    [ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (action : letI : MulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶
          (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))))
      ∀ (g : 𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶
          (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X) (x : ComplexPoint Y.over),
        (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
          (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩) • x = g • x)
    (ω : AmpleRealDivisorClass Y.scheme)
    (degree : Index → ℕ) (bulk : Index → BorelCohomologyRing (ComplexPoint Y.over) ℂ)
    (hbulk : ∀ a q, q ≠ degree a → (bulk a) q = 0)
    (f : gradedNovikovBulkCompletion ℂ (LocalizedBorelLoopCohomology (ComplexPoint Y.over) ℂ)
      ⟨localizedBorelLoopDegree (ComplexPoint Y.over) ℂ,
        localizedBorelLoopDegree_isInternal (ComplexPoint Y.over) ℂ⟩
      (effectiveNumericalCurveClasses Y.structureMap) (novikovCurveDegree Y)
      ((ampleCurveEnergy Y.structureMap ω).comp
        (effectiveNumericalCurveClasses Y.structureMap).subtype) degree)
    (q : effectiveNumericalCurveClasses Y.structureMap) (mb : BulkMonomial[degree]) :
    letI := effectiveCurveAntidiagonal Y.structureMap ω
    gradedNovikovBulkCoeff ℂ (LocalizedBorelLoopCohomology (ComplexPoint Y.over) ℂ)
        ⟨localizedBorelLoopDegree (ComplexPoint Y.over) ℂ,
          localizedBorelLoopDegree_isInternal (ComplexPoint Y.over) ℂ⟩
        (effectiveNumericalCurveClasses Y.structureMap) (novikovCurveDegree Y)
        ((ampleCurveEnergy Y.structureMap ω).comp
          (effectiveNumericalCurveClasses Y.structureMap).subtype) degree q mb
        (equivariantFundamentalSolutionEquiv Y action ω degree bulk hbulk f) =
      bulkKernelConvolution degree
        (fun q m => (equivariantFundamentalSolutionCoefficient Y action degree bulk hbulk q
          (bulkIndexExponent (d := degree) m)).restrictScalars ℂ)
        (fun q m => gradedNovikovBulkCoeff ℂ (LocalizedBorelLoopCohomology (ComplexPoint Y.over) ℂ)
          ⟨localizedBorelLoopDegree (ComplexPoint Y.over) ℂ,
            localizedBorelLoopDegree_isInternal (ComplexPoint Y.over) ℂ⟩
          (effectiveNumericalCurveClasses Y.structureMap) (novikovCurveDegree Y)
          ((ampleCurveEnergy Y.structureMap ω).comp
            (effectiveNumericalCurveClasses Y.structureMap).subtype) degree q m f) q mb := by
  classical
  letI := effectiveCurveAntidiagonal Y.structureMap ω
  rw [equivariantFundamentalSolutionEquiv_apply, bulkKernelConvolution_def]
  refine (equivariantFundamentalSolutionOperator_coeff Y action ω degree bulk hbulk f q mb).trans ?_
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun p _ =>
    Finset.sum_congr rfl fun t _ => ?_
  rw [LinearMap.restrictScalars_apply]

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

variable (ω : AmpleRealDivisorClass (W[X, I]).scheme) (degree : Index → ℕ)

local notation "Energy[" X ", " I ", " ω "]" =>
  (ampleCurveEnergy (W[X, I]).structureMap ω).comp (D[X, I]).subtype
local notation "L[" X ", " I "]" => LocalizedBorelLoopCohomology F[X, I] ℂ
local notation "Grading[" X ", " I "]" =>
  (⟨localizedBorelLoopDegree F[X, I] ℂ, localizedBorelLoopDegree_isInternal F[X, I] ℂ⟩ :
    TauCeti.InternalGrading ℂ L[X, I] ℤ)
local notation "C[" X ", " I ", " ω ", " degree "]" =>
  gradedNovikovBulkCompletion ℂ L[X, I] Grading[X, I] D[X, I] (novikovCurveDegree W[X, I])
    Energy[X, I, ω] degree
local notation "coeff[" X ", " I ", " ω ", " degree "]" =>
  gradedNovikovBulkCoeff ℂ L[X, I] Grading[X, I] D[X, I] (novikovCurveDegree W[X, I])
    Energy[X, I, ω] degree

/-- The coefficient of a rational slice at the coordinate of an effective class. -/
theorem ambientMasterRationalBulkSlice_coeff_coordinate :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∀ (f : C[X, I, ω, degree]) (m : BulkMonomial[degree]) (q : D[X, I]),
    (intoAmbientLocalizedGiventalSpace X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω)
      (masterRationalBulkSlice X I r hr hcodim g ω degree f m)).coeff
        (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q) =
      coeff[X, I, ω, degree] q m f := by
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  intro f m q
  rw [ambientMasterRationalBulkSlice_coeff]
  have h : ∃ q' : D[X, I], masterEffectiveOrdinaryCoordinate X I r hr hcodim g q' =
      masterEffectiveOrdinaryCoordinate X I r hr hcodim g q := ⟨q, rfl⟩
  exact (dif_pos h).trans (congrArg (fun z => coeff[X, I, ω, degree] z m f)
    (masterEffectiveOrdinaryCoordinate_injective X I r hr hcodim g h.choose_spec))

/-- The coefficient of a rational slice at the difference of the coordinates of two effective classes
is the value of the translated family of coefficients. -/
theorem ambientMasterRationalBulkSlice_coeff_sub :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∀ (f : C[X, I, ω, degree]) (m : BulkMonomial[degree]) (q a : D[X, I]),
    (intoAmbientLocalizedGiventalSpace X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω)
      (masterRationalBulkSlice X I r hr hcodim g ω degree f m)).coeff
        (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q -
          masterEffectiveOrdinaryCoordinate X I r hr hcodim g a) =
      curveTranslate a (fun q m => coeff[X, I, ω, degree] q m f) q m := by
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  intro f m q a
  by_cases h : ∃ q', q' + a = q
  · obtain ⟨q', rfl⟩ := h
    rw [curveTranslate_add (fun a b c h => add_right_cancel h),
      masterEffectiveOrdinaryCoordinate_add, add_sub_cancel_right,
      ambientMasterRationalBulkSlice_coeff_coordinate]
  · rw [curveTranslate_eq_zero a _ q m h, ambientMasterRationalBulkSlice_coeff]
    exact dif_neg fun ⟨q', hq'⟩ => h ⟨q', masterEffectiveOrdinaryCoordinate_injective X I r hr hcodim g
      (by rw [masterEffectiveOrdinaryCoordinate_add, hq', sub_add_cancel])⟩

variable (a b : D[X, I])
  (ha : masterEffectiveOrdinaryCoordinate X I r hr hcodim g a =
    (⟨(0, ![1, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]) -
      (⟨(0, ![0, 1, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]))
  (hb : masterEffectiveOrdinaryCoordinate X I r hr hcodim g b =
    (⟨(0, ![0, 1, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]))

include ha hb in
/-- The unit shift, in terms of its three fixed components and translations of the curve
exponents. -/
theorem masterRationalBulkShift_one_coeff_translate :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∀ (f : C[X, I, ω, degree]) (q : D[X, I]) (m : BulkMonomial[degree]),
      coeff[X, I, ω, degree] q m (masterRationalBulkShift X I r hr hcodim g ω degree 1 f) =
        masterBulkShiftComponentXt X I r hr hcodim g 1 (coeff[X, I, ω, degree] q m f) +
          masterBulkShiftComponentX X I r hr hcodim g 1
            (curveTranslate (b + a) (fun q m => coeff[X, I, ω, degree] q m f) q m) +
          masterBulkShiftComponentZ X I r hr hcodim g 1
            (curveTranslate b (fun q m => coeff[X, I, ω, degree] q m f) q m) := by
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  intro f q m
  refine (masterRationalBulkShift_coeff X I r hr hcodim g ω degree 1 f q m).trans
    ((masterBulkShift_coeff_components X I r hr hcodim g ω degree 1 f m q).trans ?_)
  have h0 : masterEffectiveOrdinaryCoordinate X I r hr hcodim g q +
      (⟨(0, ![min 0 1, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]) =
      masterEffectiveOrdinaryCoordinate X I r hr hcodim g q := by
    have hz : (⟨(0, ![min 0 1, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]) = 0 :=
      Subtype.ext (Prod.ext rfl (funext fun i => by fin_cases i <;> rfl))
    rw [hz, add_zero]
  have h1 : (⟨(0, ![1, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]) =
      masterEffectiveOrdinaryCoordinate X I r hr hcodim g (b + a) := by
    rw [masterEffectiveOrdinaryCoordinate_add, ha, hb]
    exact (add_sub_cancel _ _).symm
  rw [h0, h1, ← hb, ambientMasterRationalBulkSlice_coeff_sub,
    ambientMasterRationalBulkSlice_coeff_sub, ambientMasterRationalBulkSlice_coeff_coordinate]
  exact (add_comm _ _).trans (add_assoc _ _ _).symm

include ha hb in
/-- The inverse unit shift multiplied by `x`, in terms of its three fixed components and
translations of the curve exponents. -/
theorem masterRationalBulkShift_neg_one_coeff_translate :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∀ (f : C[X, I, ω, degree]) (q : D[X, I]) (m : BulkMonomial[degree]),
      coeff[X, I, ω, degree] q m (masterRationalBulkShift X I r hr hcodim g ω degree (-1) f) =
        masterBulkShiftComponentX X I r hr hcodim g (-1) (coeff[X, I, ω, degree] q m f) +
          masterBulkShiftComponentZ X I r hr hcodim g (-1)
            (curveTranslate a (fun q m => coeff[X, I, ω, degree] q m f) q m) +
          masterBulkShiftComponentXt X I r hr hcodim g (-1)
            (curveTranslate (b + a) (fun q m => coeff[X, I, ω, degree] q m f) q m) := by
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  intro f q m
  refine (masterRationalBulkShift_coeff X I r hr hcodim g ω degree (-1) f q m).trans
    ((masterBulkShift_coeff_components X I r hr hcodim g ω degree (-1) f m q).trans ?_)
  have hx : (⟨(0, ![1, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]) =
      masterEffectiveOrdinaryCoordinate X I r hr hcodim g (b + a) := by
    rw [masterEffectiveOrdinaryCoordinate_add, ha, hb]
    exact (add_sub_cancel _ _).symm
  have h0 : masterEffectiveOrdinaryCoordinate X I r hr hcodim g q +
      (⟨(0, ![min 0 (-1), 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]) =
      masterEffectiveOrdinaryCoordinate X I r hr hcodim g q -
        masterEffectiveOrdinaryCoordinate X I r hr hcodim g (b + a) := by
    rw [← hx]
    refine (congrArg (_ + ·) (Subtype.ext (Prod.ext (neg_zero).symm (funext fun i => ?_)))).trans
      (sub_eq_add_neg _ _).symm
    fin_cases i <;> rfl
  have h1 : (⟨(0, ![-1, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]) =
      -masterEffectiveOrdinaryCoordinate X I r hr hcodim g (b + a) := by
    rw [← hx]
    refine Subtype.ext (Prod.ext (neg_zero).symm (funext fun i => ?_))
    fin_cases i <;> rfl
  have h2 : (⟨(0, ![0, -1, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]) =
      -masterEffectiveOrdinaryCoordinate X I r hr hcodim g b := by
    rw [hb]
    refine Subtype.ext (Prod.ext (neg_zero).symm (funext fun i => ?_))
    fin_cases i <;> rfl
  have h3 : masterEffectiveOrdinaryCoordinate X I r hr hcodim g q -
      masterEffectiveOrdinaryCoordinate X I r hr hcodim g (b + a) -
        -masterEffectiveOrdinaryCoordinate X I r hr hcodim g (b + a) =
      masterEffectiveOrdinaryCoordinate X I r hr hcodim g q :=
    (sub_neg_eq_add _ _).trans (sub_add_cancel _ _)
  have h4 : masterEffectiveOrdinaryCoordinate X I r hr hcodim g q -
      masterEffectiveOrdinaryCoordinate X I r hr hcodim g (b + a) -
        -masterEffectiveOrdinaryCoordinate X I r hr hcodim g b =
      masterEffectiveOrdinaryCoordinate X I r hr hcodim g q -
        masterEffectiveOrdinaryCoordinate X I r hr hcodim g a := by
    rw [masterEffectiveOrdinaryCoordinate_add, sub_neg_eq_add, ← sub_sub,
      sub_right_comm, sub_add_cancel]
  rw [h0, h1, h2, h3, h4, ambientMasterRationalBulkSlice_coeff_sub,
    ambientMasterRationalBulkSlice_coeff_sub, ambientMasterRationalBulkSlice_coeff_coordinate]

end HodgeAtoms
