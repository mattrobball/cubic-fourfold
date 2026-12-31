module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_shift
import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_shift.api
import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate.degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.countable_super_polynomial_algebra_public.monomialBidegree

public noncomputable section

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

include X I r hr hcodim g ω degree

/-- If the coefficients of a series have the degrees of a homogeneous element of weight `w`, then
the ambient coefficient of its bulk slice at a shifted ordinary coordinate has the shifted degree. -/
theorem ambientMasterRationalBulkSlice_mem_degree :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∀ (w : ℤ) (f : C[X, I, ω, degree]),
      (∀ q m, coeff[X, I, ω, degree] q m f ∈ localizedBorelLoopDegree F[X, I] ℂ
        (w - novikovCurveDegree W[X, I] q - (CountableSuperPolynomialAlgebra.monomialBidegree degree m).1)) →
      ∀ (q : D[X, I]) (m : BulkMonomial[degree]) (t : masterOrdinaryCoordinateSubgroup N₁[X.over]),
        (intoAmbientLocalizedGiventalSpace X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω)
          (masterRationalBulkSlice X I r hr hcodim g ω degree f m)).coeff
            (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q + t) ∈
          localizedBorelLoopDegree F[X, I] ℂ (w - novikovCurveDegree W[X, I] q -
            (equivariantCurveLattice ℂ X.over I r hr hcodim _ g).1.2.2.2 t.val - (CountableSuperPolynomialAlgebra.monomialBidegree degree m).1) := by
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  refine fun w f hf q m t => ?_
  rw [ambientMasterRationalBulkSlice_coeff]
  by_cases h : ∃ q' : D[X, I], masterEffectiveOrdinaryCoordinate X I r hr hcodim g q' =
      masterEffectiveOrdinaryCoordinate X I r hr hcodim g q + t
  · rw [dif_pos h]
    have h1 := hf h.choose m
    rw [masterEffectiveOrdinaryCoordinate_degree_add X I r hr hcodim g q h.choose t h.choose_spec,
      ← sub_sub] at h1
    exact h1
  · rw [dif_neg h]
    exact Submodule.zero_mem _

/-- The normalized shift of order `k` raises the weight of a homogeneous series by
`2 * k - 4 * min 0 k`. For `k = 1` and for `k = -1` this is two. -/
theorem masterRationalBulkShift_mem_degree :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∀ (k w : ℤ) (f : C[X, I, ω, degree]),
      (∀ q m, coeff[X, I, ω, degree] q m f ∈ localizedBorelLoopDegree F[X, I] ℂ
        (w - novikovCurveDegree W[X, I] q - (CountableSuperPolynomialAlgebra.monomialBidegree degree m).1)) →
      ∀ (q : D[X, I]) (m : BulkMonomial[degree]),
        coeff[X, I, ω, degree] q m (masterRationalBulkShift X I r hr hcodim g ω degree k f) ∈
          localizedBorelLoopDegree F[X, I] ℂ
            (w + (2 * k - 4 * min 0 k) - novikovCurveDegree W[X, I] q - (CountableSuperPolynomialAlgebra.monomialBidegree degree m).1) := by
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  refine fun k w f hf q m => ?_
  have hamb := ambientMasterRationalBulkSlice_mem_degree (X := X) (I := I) (r := r) (hr := hr)
    (hcodim := hcodim) (g := g) (ω := ω) (degree := degree) w f hf q m
  have hstep := masterLatticeDegree_step (X := X) (I := I) (r := r) (hr := hr)
    (hcodim := hcodim) (g := g) (ω := ω) (degree := degree)
  rw [masterRationalBulkShift_coeff X I r hr hcodim g ω degree k f q m,
    masterBulkShift_coeff_components (X := X) (I := I) (r := r) (hr := hr)
    (hcodim := hcodim) (g := g) (ω := ω) (degree := degree) k f m q]
  have ex : ((⟨(0, ![min 0 k, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]) -
      ⟨(0, ![k, 0, 0]), rfl⟩).val = (0, ![min 0 k - k, 0, 0]) :=
    Prod.ext (sub_self _) (funext fun i => by fin_cases i <;> simp)
  have ez : ((⟨(0, ![min 0 k, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]) -
      ⟨(0, ![0, k, 0]), rfl⟩).val = (0, ![min 0 k, -k, 0]) :=
    Prod.ext (sub_self _) (funext fun i => by fin_cases i <;> simp)
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · have h1 := masterBulkShiftComponentX_mem_degree (X := X) (I := I) (r := r) (hr := hr)
      (hcodim := hcodim) (g := g) (ω := ω) (degree := degree) k _ _ (hamb (⟨(0, ![min 0 k, 0, 0]), rfl⟩ - ⟨(0, ![k, 0, 0]), rfl⟩))
    rw [ex, hstep, ← add_sub_assoc (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q)] at h1
    refine (congrArg (fun v => _ ∈ localizedBorelLoopDegree F[X, I] ℂ v) ?_).mp h1
    ring
  · have h1 := masterBulkShiftComponentZ_mem_degree (X := X) (I := I) (r := r) (hr := hr)
      (hcodim := hcodim) (g := g) (ω := ω) (degree := degree) k _ _ (hamb (⟨(0, ![min 0 k, 0, 0]), rfl⟩ - ⟨(0, ![0, k, 0]), rfl⟩))
    rw [ez, hstep, ← add_sub_assoc (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q)] at h1
    refine (congrArg (fun v => _ ∈ localizedBorelLoopDegree F[X, I] ℂ v) ?_).mp h1
    ring
  · have h1 := masterBulkShiftComponentXt_mem_degree (X := X) (I := I) (r := r) (hr := hr)
      (hcodim := hcodim) (g := g) (ω := ω) (degree := degree) k _ _ (hamb ⟨(0, ![min 0 k, 0, 0]), rfl⟩)
    rw [hstep] at h1
    refine (congrArg (fun v => _ ∈ localizedBorelLoopDegree F[X, I] ℂ v) ?_).mp h1
    ring

end HodgeAtoms
