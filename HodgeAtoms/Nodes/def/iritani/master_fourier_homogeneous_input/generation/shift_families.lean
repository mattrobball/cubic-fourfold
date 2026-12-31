module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_shift
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_operator
public import HodgeAtoms.Nodes.«def».iritani.master_borel_exceptional_gysin_pullback
public import HodgeAtoms.Nodes.«def».iritani.borel_loop_map
public import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion
public import HodgeAtoms.Nodes.«def».iritani.master_borel_kirwan_evaluation_public.masterKirwanMapTotal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.countable_super_polynomial_algebra_public.monomialBidegree
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.generation.convolution_order
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.generation.shift_system
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.generation.shift_values
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.generation.homogeneous_family
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.generation.conjugated_convolution
import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_shift.conjugated_degree
import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_shift.api
import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate.degree
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_operator.kernel
import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion.api
import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.map
import HodgeAtoms.Nodes.«def».iritani.borel_loop_integer_grading_public.borelLoopIntegerGrading.api
import HodgeAtoms.Nodes.«def».iritani.borel_loop_integer_grading_public.borelLoopIntegerDegree.api

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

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
local notation "BulkMonomial[" degree "]" =>
  (({a : Index // Even (degree a)} →₀ ℕ) × Finset {a : Index // Odd (degree a)})
local notation "coeff[" X ", " I ", " ω ", " degree "]" =>
  gradedNovikovBulkCoeff ℂ L[X, I] Grading[X, I] D[X, I] (novikovCurveDegree W[X, I])
    Energy[X, I, ω] degree


variable (bulk : letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    Index → BorelCohomologyRing F[X, I] ℂ)
  (hbulk : ∀ a q, q ≠ degree a → (bulk a) q = 0)
  (a b : D[X, I])
  (ha : masterEffectiveOrdinaryCoordinate X I r hr hcodim g a =
    (⟨(0, ![1, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]) -
      (⟨(0, ![0, 1, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]))
  (hb : masterEffectiveOrdinaryCoordinate X I r hr hcodim g b =
    (⟨(0, ![0, 1, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]))

local notation "Ker[" X ", " I ", " g ", " degree ", " bulk ", " hbulk "]" =>
  (fun (q : D[X, I]) (m : BulkMonomial[degree]) =>
    (@equivariantFundamentalSolutionCoefficient W[X, I] (masterTargetModObj g)
      (masterTargetMulAction g) (masterTarget_continuousSMul g) (masterTarget_action_coordinates g)
      Index _ degree (fun a => bulk a) hbulk q (bulkIndexExponent (d := degree) m)).restrictScalars ℂ)
local notation "Sol[" X ", " I ", " g ", " ω ", " degree ", " bulk ", " hbulk "]" =>
  (@equivariantFundamentalSolutionEquiv W[X, I] (masterTargetModObj g) (masterTargetMulAction g)
    (masterTarget_continuousSMul g) (masterTarget_action_coordinates g) ω degree
    (fun a => bulk a) hbulk)

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Loop[" X ", " I "]" => BorelLoopCohomologyRing F[X, I] ℂ
local notation "LoopZ[" X ", " I "]" =>
  BorelLoopCohomologyRing (ComplexPoint (Over.mk ((I).subschemeι ≫ (SmoothProjectiveComplexVariety.over X).hom))) ℂ
local notation "ι[" X ", " I "]" => borelLoopToRational F[X, I]
local notation "exc[" X ", " I ", " r ", " hr ", " hcodim ", " g ", " h "]" =>
  borelLoopMap (masterBorelExceptionalGysinPullback (SmoothProjectiveComplexVariety.over X)
    ⟨inferInstance, inferInstance⟩ I r hr hcodim g h)
local notation "Incl[" X ", " I ", " ω ", " degree "]" =>
  rationalBulkLatticeInclusion F[X, I] D[X, I] (novikovCurveDegree W[X, I]) Energy[X, I, ω] degree
local notation "coeffP[" X ", " I ", " ω ", " degree "]" =>
  gradedNovikovBulkCoeff ℂ (BorelLoopCohomologyRing F[X, I] ℂ) (borelLoopIntegerGrading F[X, I])
    D[X, I] (novikovCurveDegree W[X, I]) Energy[X, I, ω] degree

variable (h : DegenerationHyperplaneClasses g)

/-- A homogeneous family of polynomial loops is the family of coefficients of a series, and each of the
two shifts of the solution of this series is the solution of a homogeneous family of weight two
higher. -/
theorem masterShift_homogeneous_family (k : ℤ) (hk : k = 1 ∨ k = -1) (w : ℤ) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    letI := effectiveCurveAntidiagonal (W[X, I]).structureMap ω
    ∀ (u : D[X, I] → BulkMonomial[degree] → Loop[X, I]),
      (∀ q m, u q m ∈ (borelLoopIntegerGrading F[X, I]).piece
        (w - novikovCurveDegree W[X, I] q -
          (CountableSuperPolynomialAlgebra.monomialBidegree degree m).1)) →
      ∃ (x : C[X, I, ω, degree]) (v : D[X, I] → BulkMonomial[degree] → Loop[X, I]),
        (∀ q m, coeff[X, I, ω, degree] q m x = ι[X, I] (u q m)) ∧
        (∀ q m, v q m ∈ (borelLoopIntegerGrading F[X, I]).piece
          (w + 2 - novikovCurveDegree W[X, I] q -
            (CountableSuperPolynomialAlgebra.monomialBidegree degree m).1)) ∧
        ∀ q m, bulkKernelConvolution degree Ker[X, I, g, degree, bulk, hbulk]
            (fun q m => ι[X, I] (v q m)) q m =
          coeff[X, I, ω, degree] q m (masterRationalBulkShift X I r hr hcodim g ω degree k
            (Sol[X, I, g, ω, degree, bulk, hbulk] x)) := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI := effectiveCurveAntidiagonal (W[X, I]).structureMap ω
  intro u hu
  obtain ⟨x, hx⟩ := gradedNovikovBulkCompletion_exists_of_homogeneous ℂ
    (borelLoopIntegerGrading F[X, I]) (novikovCurveDegree W[X, I]) Energy[X, I, ω] degree
    (effectiveCurveEnergy_finite W[X, I] ω) w u hu
  obtain ⟨v, hv, hv'⟩ := exists_homogeneous_conjugated_shift X I r hr hcodim g ω degree bulk hbulk
    k hk w x (fun q m => by rw [hx]; exact hu q m)
  refine ⟨Incl[X, I, ω, degree] x, v, fun q m => ?_, hv, fun q m => ?_⟩
  · rw [rationalBulkLatticeInclusion_eq_map]
    exact (gradedNovikovBulkMap_coeff (borelLoopIntegerGrading F[X, I]) Grading[X, I] D[X, I]
      (novikovCurveDegree W[X, I]) Energy[X, I, ω] degree (borelLoopToRational F[X, I])
      (borelLoopLocalization_preservesDegree F[X, I]) x q m).trans (congrArg _ (hx q m))
  · refine Eq.trans ?_ (masterConjugatedRationalBulkShift_convolution X I r hr hcodim g ω degree bulk
      hbulk k (Incl[X, I, ω, degree] x) q m)
    refine congrArg (fun f => bulkKernelConvolution degree Ker[X, I, g, degree, bulk, hbulk] f q m)
      (funext₂ fun q m => ?_)
    exact (hv' q m).trans (congrArg _ (masterConjugatedRationalBulkShift_apply X I r hr hcodim g ω
      degree bulk hbulk k (Incl[X, I, ω, degree] x)).symm)

include ha hb in
/-- The unit shift of the solution of a homogeneous family, in terms of the convolution. -/
theorem masterShift_one_homogeneous_family (w : ℤ) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    letI := effectiveCurveAntidiagonal (W[X, I]).structureMap ω
    ∀ (u : D[X, I] → BulkMonomial[degree] → Loop[X, I]),
      (∀ q m, u q m ∈ (borelLoopIntegerGrading F[X, I]).piece
        (w - novikovCurveDegree W[X, I] q -
          (CountableSuperPolynomialAlgebra.monomialBidegree degree m).1)) →
      ∃ v : D[X, I] → BulkMonomial[degree] → Loop[X, I],
        (∀ q m, v q m ∈ (borelLoopIntegerGrading F[X, I]).piece
          (w + 2 - novikovCurveDegree W[X, I] q -
            (CountableSuperPolynomialAlgebra.monomialBidegree degree m).1)) ∧
        ∀ q m, bulkKernelConvolution degree Ker[X, I, g, degree, bulk, hbulk]
            (fun q m => ι[X, I] (v q m)) q m =
          masterBulkShiftComponentXt X I r hr hcodim g 1
            (bulkKernelConvolution degree Ker[X, I, g, degree, bulk, hbulk]
              (fun q m => ι[X, I] (u q m)) q m) +
          masterBulkShiftComponentX X I r hr hcodim g 1
            (curveTranslate (b + a) (bulkKernelConvolution degree
              Ker[X, I, g, degree, bulk, hbulk] (fun q m => ι[X, I] (u q m))) q m) +
          masterBulkShiftComponentZ X I r hr hcodim g 1
            (curveTranslate b (bulkKernelConvolution degree
              Ker[X, I, g, degree, bulk, hbulk] (fun q m => ι[X, I] (u q m))) q m) := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI := effectiveCurveAntidiagonal (W[X, I]).structureMap ω
  intro u hu
  obtain ⟨x, v, hx, hv, hv'⟩ := masterShift_homogeneous_family X I r hr hcodim g ω degree bulk hbulk
    1 (Or.inl rfl) w u hu
  have e : (fun q m => coeff[X, I, ω, degree] q m x) = fun q m => ι[X, I] (u q m) := funext₂ hx
  refine ⟨v, hv, fun q m => (hv' q m).trans ?_⟩
  have h1 := masterRationalBulkShift_one_convolution X I r hr hcodim g ω degree bulk hbulk a b ha hb x q m
  rw [e] at h1
  exact h1

include ha hb in
/-- The inverse unit shift, multiplied by `x`, of the solution of a homogeneous family, in terms of the convolution. -/
theorem masterShift_neg_one_homogeneous_family (w : ℤ) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    letI := effectiveCurveAntidiagonal (W[X, I]).structureMap ω
    ∀ (u : D[X, I] → BulkMonomial[degree] → Loop[X, I]),
      (∀ q m, u q m ∈ (borelLoopIntegerGrading F[X, I]).piece
        (w - novikovCurveDegree W[X, I] q -
          (CountableSuperPolynomialAlgebra.monomialBidegree degree m).1)) →
      ∃ v : D[X, I] → BulkMonomial[degree] → Loop[X, I],
        (∀ q m, v q m ∈ (borelLoopIntegerGrading F[X, I]).piece
          (w + 2 - novikovCurveDegree W[X, I] q -
            (CountableSuperPolynomialAlgebra.monomialBidegree degree m).1)) ∧
        ∀ q m, bulkKernelConvolution degree Ker[X, I, g, degree, bulk, hbulk]
            (fun q m => ι[X, I] (v q m)) q m =
          masterBulkShiftComponentX X I r hr hcodim g (-1)
            (bulkKernelConvolution degree Ker[X, I, g, degree, bulk, hbulk]
              (fun q m => ι[X, I] (u q m)) q m) +
          masterBulkShiftComponentZ X I r hr hcodim g (-1)
            (curveTranslate a (bulkKernelConvolution degree
              Ker[X, I, g, degree, bulk, hbulk] (fun q m => ι[X, I] (u q m))) q m) +
          masterBulkShiftComponentXt X I r hr hcodim g (-1)
            (curveTranslate (b + a) (bulkKernelConvolution degree
              Ker[X, I, g, degree, bulk, hbulk] (fun q m => ι[X, I] (u q m))) q m) := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI := effectiveCurveAntidiagonal (W[X, I]).structureMap ω
  intro u hu
  obtain ⟨x, v, hx, hv, hv'⟩ := masterShift_homogeneous_family X I r hr hcodim g ω degree bulk hbulk
    (-1) (Or.inr rfl) w u hu
  have e : (fun q m => coeff[X, I, ω, degree] q m x) = fun q m => ι[X, I] (u q m) := funext₂ hx
  refine ⟨v, hv, fun q m => (hv' q m).trans ?_⟩
  have h1 := masterRationalBulkShift_neg_one_convolution X I r hr hcodim g ω degree bulk hbulk a b ha hb x q m
  rw [e] at h1
  exact h1

include ω ha in
/-- The Novikov degree of the class with coordinate `x - y`. -/
theorem masterFibreClass_degree : novikovCurveDegree W[X, I] a = 4 - 2 * (r : ℤ) := by
  rw [masterEffectiveOrdinaryCoordinate_degree X I r hr hcodim g a, ha]
  have h1 := masterLatticeDegree_step X I r hr hcodim g ω (fun _ => 0) 1 (-1)
  have h2 : ((⟨(0, ![1, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]) -
      (⟨(0, ![0, 1, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over])).val =
      (0, ![1, -1, 0]) := by
    refine Prod.ext (sub_zero _) (funext fun i => ?_)
    fin_cases i <;> rfl
  rw [h2, h1]
  ring


end HodgeAtoms
