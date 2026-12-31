module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.pairing_abstract
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_ops
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetModObj
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_continuousSMul
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_action_coordinates
public import HodgeAtoms.Nodes.def.standard_projective_line_scaling_action_public.projectiveLineChartAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry_public.degenerationGeometry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_ample_energy_pos_and_finite
public import HodgeAtoms.Nodes.change.effective_curve_antidiagonal
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.degree
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.unitarity_homogeneous_constant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.unitarity_zero_case
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.unitarity_expansion
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.unitarity_point

public noncomputable section

open scoped BigOperators

namespace HodgeAtoms

attribute [local instance] Classical.propDecidable

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped MonObj TensorProduct

set_option quotPrecheck false
set_option linter.style.haveILetI false

local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Index'" => {a : ℕ // 0 < a}
local notation "W'[" X ", " I "]" => masterEquivariantTarget X I
local notation "F'[" X ", " I "]" => ComplexPoint (W'[X, I]).over
local notation "D'[" X ", " I "]" => effectiveNumericalCurveClasses (W'[X, I]).structureMap
local notation "L'[" X ", " I "]" => LocalizedBorelLoopCohomology F'[X, I] ℂ
local notation "loop'[" X ", " I "]" => BorelLoopCohomologyRing F'[X, I] ℂ
local notation "BulkMonomial'[" degree "]" =>
  (({a : Index' // Even (degree a)} →₀ ℕ) × Finset {a : Index' // Odd (degree a)})
local notation "A" => HomogeneousParameterLocalization ℂ

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨T', projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
  (ω : AmpleRealDivisorClass (W'[X, I]).scheme) (degree : Index' → ℕ)
  (bulk : letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    Index' → BorelCohomologyRing F'[X, I] ℂ)
  (hbulk : ∀ a q, q ≠ degree a → (bulk a) q = 0)

/-- Moving the sign from the first Laurent index to the second multiplies
the entire coefficient by the sign of its total order. -/
theorem unitarity_flip_sum {R : Type*} [CommRing R] (N : ℕ) (s : ℤ) (c : ℕ → R) :
    s • (∑ j ∈ Finset.range (N + 1), (-1 : R) ^ (N - j) * c j) =
      (-1 : R) ^ N * ∑ j ∈ Finset.range (N + 1), (-1 : R) ^ j * (s : R) * c j := by
  rw [zsmul_eq_mul, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h := Nat.sub_add_cancel (Finset.mem_range_succ_iff.mp hj)
  have hsign : (-1 : R) ^ N * (-1 : R) ^ j = (-1 : R) ^ (N - j) := by
    calc
      _ = ((-1 : R) ^ (N - j) * (-1 : R) ^ j) * (-1 : R) ^ j := by
        rw [← pow_add (-1 : R) (N - j) j, h]
      _ = _ := by rw [mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, mul_one]
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, hsign, mul_comm (s : R)]

local notation "Exp" => (Index' →₀ ℕ)

/-- It suffices to expand individual pairings on homogeneous constant classes
and verify the coefficient identity with the sign on the first Laurent index.
The identity corner needs no expansion. -/
theorem masterKernelUnitarity_of_pairing_coefficients :
    let test := (algebraMap A (LocalizedBorelLoopCohomology PUnit.{1} ℂ)).toAddMonoidHom
    let embed := (Polynomial.aeval (R := ℂ) (borelLambda PUnit.{1} ℂ)).toRingHom.toAddMonoidHom
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    letI := effectiveCurveAntidiagonal (W'[X, I]).structureMap ω
    let K : D'[X, I] → Exp → L'[X, I] →ₗ[ℂ] L'[X, I] :=
      fun q u => (equivariantFundamentalSolutionCoefficient (W'[X, I])
        (masterTarget_action_coordinates g) degree bulk hbulk q u).restrictScalars ℂ
    let Q := masterLocalizedPairing X I r hr hcodim g
    let par := (localizedBorelLoopParity F'[X, I]).toLinearMap.restrictScalars ℂ
    let flip := (localizedBorelLoopFlip F'[X, I]).toLinearMap
    (∀ (a b : BorelCohomologyRing F'[X, I] ℂ) (na nb : ℕ),
      (∀ i, i ≠ na → a i = 0) → (∀ i, i ≠ nb → b i = 0) →
      ∀ (q : D'[X, I]) (m : BulkMonomial'[degree]), ¬(q = 0 ∧ m = (0, ∅)) →
      ∃ c : D'[X, I] × D'[X, I] → Exp × Exp → ℕ → ℕ → Polynomial ℂ,
        (∀ e ∈ Finset.antidiagonal q, ∀ u ∈ Finset.antidiagonal (bulkIndexExponent (d := degree) m),
          BorelLoopExpansionAtInfinity PUnit.{1} ℂ
            (test (Q ((par ^ (u.2.toMultiset.toList.countP fun i => decide (Odd (degree i))))
              (K e.1 u.1 (borelLoopToRational F'[X, I] (Polynomial.C a))))
              (flip (K e.2 u.2 (borelLoopToRational F'[X, I] (Polynomial.C b))))))
            (fun k => if k ≤ 0 then embed (∑ j ∈ Finset.range ((-k).toNat + 1),
              (-1 : Polynomial ℂ) ^ ((-k).toNat - j) * c e u j ((-k).toNat - j)) else 0)) ∧
        ∀ N : ℕ, (∑ e ∈ Finset.antidiagonal q,
          ∑ u ∈ Finset.antidiagonal (bulkIndexExponent (d := degree) m),
          ∑ j ∈ Finset.range (N + 1), (-1 : Polynomial ℂ) ^ j *
            (bulkKoszulSign (fun i => if decide (Odd (degree i)) then 1 else 0)
              ((u.1.toMultiset.sort (· ≤ ·) ++ u.2.toMultiset.sort (· ≤ ·)).get) : Polynomial ℂ) *
            c e u j (N - j)) = 0) →
    ∀ (v : L'[X, I]) (p : loop'[X, I]) (q : D'[X, I]) (m : BulkMonomial'[degree]),
      bulkPairingConvolution degree Q par flip
        (fun e u => K e (bulkIndexExponent (d := degree) u) v)
        (fun e u => K e (bulkIndexExponent (d := degree) u) (borelLoopToRational F'[X, I] p)) q m =
          if q = 0 ∧ m = (0, ∅) then Q v (flip (borelLoopToRational F'[X, I] p)) else 0 := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI := effectiveCurveAntidiagonal (W'[X, I]).structureMap ω
  intro test embed K Q par flip h
  refine masterKernelUnitarity_of_homogeneous_constant X I r hr hcodim g ω degree bulk hbulk ?_
  intro a b na nb ha hb q m
  by_cases hz : q = 0 ∧ m = (0, ∅)
  · obtain ⟨rfl, rfl⟩ := hz
    rw [ite_eq_left ⟨rfl, rfl⟩]
    exact masterKernelUnitarity_zero X I r hr hcodim g ω degree bulk hbulk
      (borelLoopToRational F'[X, I] (Polynomial.C a)) (Polynomial.C b)
  rw [ite_eq_right hz]
  obtain ⟨c, hexp, hcoeff⟩ := h a b na nb ha hb q m hz
  refine bulkPairingConvolution_zero_of_expansions degree Q par flip
    (fun e u => K e u (borelLoopToRational F'[X, I] (Polynomial.C a)))
    (fun e u => K e u (borelLoopToRational F'[X, I] (Polynomial.C b))) q m test localizedBorelLoop_point_injective
    (fun e u N => embed (∑ j ∈ Finset.range (N + 1),
      (-1 : Polynomial ℂ) ^ (N - j) * c e u j (N - j))) hexp ?_
  intro N
  have hv := congrArg embed (congrArg (fun x : Polynomial ℂ => (-1 : Polynomial ℂ) ^ N * x)
    (hcoeff N))
  simp only [mul_zero, map_zero] at hv
  refine Eq.trans ?_ hv
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← map_zsmul, unitarity_flip_sum N _ (fun j => c e u j (N - j))]

end HodgeAtoms
