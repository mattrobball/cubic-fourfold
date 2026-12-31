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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.effective_curve_antidiagonal_zero
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.constant_loops_span
import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion.api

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

/-- Reduction of localized unitarity of the fundamental-solution kernel coefficient
from arbitrary localized loops to constant unlocalized Borel classes: if the
signed pairing convolution identity holds for both inputs constant polynomial
loops, then it holds for every localized Borel loop and every polynomial Borel
loop. -/
theorem masterKernelUnitarity_of_constant :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    letI := effectiveCurveAntidiagonal (W'[X, I]).structureMap ω
    let KM : D'[X, I] → BulkMonomial'[degree] → (L'[X, I] →ₗ[ℂ] L'[X, I]) :=
      fun q m => (equivariantFundamentalSolutionCoefficient (W'[X, I])
        (masterTarget_action_coordinates g) degree bulk hbulk q
        (bulkIndexExponent (d := degree) m)).restrictScalars ℂ
    let Q : L'[X, I] →ₗ[A]
        L'[X, I] →ₗ[A] A :=
      masterLocalizedPairing X I r hr hcodim g
    let par : L'[X, I] →ₗ[ℂ] L'[X, I] :=
      (localizedBorelLoopParity F'[X, I]).toLinearMap.restrictScalars ℂ
    let flip : L'[X, I] →ₗ[ℂ] L'[X, I] :=
      (localizedBorelLoopFlip F'[X, I]).toLinearMap
    (∀ (a b : BorelCohomologyRing F'[X, I] ℂ) (q : D'[X, I])
        (mb : BulkMonomial'[degree]),
      bulkPairingConvolution degree Q par flip
          (fun q' m' => KM q' m' (borelLoopToRational F'[X, I] (Polynomial.C a)))
          (fun q' m' => KM q' m' (borelLoopToRational F'[X, I] (Polynomial.C b))) q mb =
        if q = 0 ∧ mb = (0, ∅) then
          Q (borelLoopToRational F'[X, I] (Polynomial.C a))
            (flip (borelLoopToRational F'[X, I] (Polynomial.C b))) else 0) →
    ∀ (v : L'[X, I]) (p' : loop'[X, I]) (q : D'[X, I])
      (mb : BulkMonomial'[degree]),
      bulkPairingConvolution degree Q par flip (fun q' m' => KM q' m' v)
        (fun q' m' => KM q' m' (borelLoopToRational F'[X, I] p')) q mb =
        if q = 0 ∧ mb = (0, ∅) then
          Q v (flip (borelLoopToRational F'[X, I] p')) else 0 := by
  classical
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI := effectiveCurveAntidiagonal (W'[X, I]).structureMap ω
  let H := BorelCohomologyRing F'[X, I] ℂ
  let L := L'[X, I]
  let KM : D'[X, I] → BulkMonomial'[degree] → (L →ₗ[ℂ] L) :=
    fun q m => (equivariantFundamentalSolutionCoefficient (W'[X, I])
      (masterTarget_action_coordinates g) degree bulk hbulk q
      (bulkIndexExponent (d := degree) m)).restrictScalars ℂ
  let Q : L →ₗ[A] L →ₗ[A] A :=
    masterLocalizedPairing X I r hr hcodim g
  let par : L →ₗ[ℂ] L :=
    (localizedBorelLoopParity F'[X, I]).toLinearMap.restrictScalars ℂ
  let flip : L →ₗ[ℂ] L :=
    (localizedBorelLoopFlip F'[X, I]).toLinearMap
  change (∀ (a b : H) (q : D'[X, I]) (mb : BulkMonomial'[degree]),
      bulkPairingConvolution degree Q par flip
          (fun q' m' => KM q' m' (borelLoopToRational F'[X, I] (Polynomial.C a)))
          (fun q' m' => KM q' m' (borelLoopToRational F'[X, I] (Polynomial.C b))) q mb =
        if q = 0 ∧ mb = (0, ∅) then
          Q (borelLoopToRational F'[X, I] (Polynomial.C a))
            (flip (borelLoopToRational F'[X, I] (Polynomial.C b))) else 0) →
    ∀ (v : L) (p' : loop'[X, I]) (q : D'[X, I])
      (mb : BulkMonomial'[degree]),
      bulkPairingConvolution degree Q par flip (fun q' m' => KM q' m' v)
        (fun q' m' => KM q' m' (borelLoopToRational F'[X, I] p')) q mb =
        if q = 0 ∧ mb = (0, ∅) then
          Q v (flip (borelLoopToRational F'[X, I] p')) else 0
  intro hconst
  have hKM_smul : ∀ (q : D'[X, I]) (m : BulkMonomial'[degree]) (a : A) (w : L),
      KM q m (a • w) = a • KM q m w := by
    intro q m a w
    exact (equivariantFundamentalSolutionCoefficient (W'[X, I])
      (masterTarget_action_coordinates g) degree bulk hbulk q
      (bulkIndexExponent (d := degree) m)).map_smul a w
  have hpar_smul : ∀ (a : A) (w : L), par (a • w) = a • par w := by
    intro a w
    exact (localizedBorelLoopParity F'[X, I]).toLinearMap.map_smul a w
  have hflip_smul : ∀ (a : A) (w : L),
      flip (a • w) = homogeneousParameterNegateZ ℂ a • flip w := by
    intro a w
    simpa [flip] using localizedBorelLoopFlip_smul F'[X, I] a w
  have hQ_smul_left : ∀ (a : A) (x y : L), Q (a • x) y = a • Q x y := by
    intro a x y
    have h := Q.map_smul a x
    have h' := congrArg (fun f : L →ₗ[A] A => f y) h
    simpa [LinearMap.smul_apply] using h'
  have hQ_smul_right : ∀ (a : A) (x y : L), Q x (a • y) = a • Q x y := by
    intro a x y
    exact (Q x).map_smul a y
  have hpar_pow_smul : ∀ (n : ℕ) (a : A) (w : L),
      (par ^ n) (a • w) = a • (par ^ n) w := by
    intro n
    induction n with
    | zero =>
      intro a w
      simp
    | succ n ih =>
      intro a w
      calc (par ^ (n + 1)) (a • w)
          = (par ^ n * par) (a • w) := by rw [pow_succ]
        _ = (par ^ n) (par (a • w)) := Module.End.mul_apply _ _ _
        _ = (par ^ n) (a • par w) := by rw [hpar_smul]
        _ = a • (par ^ n) (par w) := ih a (par w)
        _ = a • (par ^ n * par) w := by rw [Module.End.mul_apply]
        _ = a • (par ^ (n + 1)) w := by rw [pow_succ]
  have hleft_add : ∀ (gseq : D'[X, I] → BulkMonomial'[degree] → L)
      (v₁ v₂ : L) (q : D'[X, I]) (mb : BulkMonomial'[degree]),
      bulkPairingConvolution degree Q par flip (fun q' m' => KM q' m' (v₁ + v₂))
          gseq q mb =
        bulkPairingConvolution degree Q par flip (fun q' m' => KM q' m' v₁) gseq q mb +
          bulkPairingConvolution degree Q par flip (fun q' m' => KM q' m' v₂) gseq q mb := by
    intro gseq v₁ v₂ q mb
    simp only [bulkPairingConvolution_def, map_add, LinearMap.add_apply, smul_add,
      Finset.sum_add_distrib]
  have hleft_smul : ∀ (gseq : D'[X, I] → BulkMonomial'[degree] → L)
      (a : A) (v : L) (q : D'[X, I]) (mb : BulkMonomial'[degree]),
      bulkPairingConvolution degree Q par flip (fun q' m' => KM q' m' (a • v))
          gseq q mb =
        a • bulkPairingConvolution degree Q par flip (fun q' m' => KM q' m' v)
          gseq q mb := by
    intro gseq a v q mb
    rw [bulkPairingConvolution_def, bulkPairingConvolution_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hKM_smul, hpar_pow_smul, hQ_smul_left]
    exact smul_comm _ _ _
  have hright_add : ∀ (fseq : D'[X, I] → BulkMonomial'[degree] → L)
      (w₁ w₂ : L) (q : D'[X, I]) (mb : BulkMonomial'[degree]),
      bulkPairingConvolution degree Q par flip fseq
          (fun q' m' => KM q' m' (w₁ + w₂)) q mb =
        bulkPairingConvolution degree Q par flip fseq
            (fun q' m' => KM q' m' w₁) q mb +
          bulkPairingConvolution degree Q par flip fseq
            (fun q' m' => KM q' m' w₂) q mb := by
    intro fseq w₁ w₂ q mb
    simp only [bulkPairingConvolution_def, map_add, LinearMap.add_apply, smul_add,
      Finset.sum_add_distrib]
  have hright_smul : ∀ (fseq : D'[X, I] → BulkMonomial'[degree] → L)
      (a : A) (w : L) (q : D'[X, I]) (mb : BulkMonomial'[degree]),
      bulkPairingConvolution degree Q par flip fseq
          (fun q' m' => KM q' m' (a • w)) q mb =
        homogeneousParameterNegateZ ℂ a •
          bulkPairingConvolution degree Q par flip fseq
            (fun q' m' => KM q' m' w) q mb := by
    intro fseq a w q mb
    rw [bulkPairingConvolution_def, bulkPairingConvolution_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hKM_smul, hflip_smul, hQ_smul_right]
    exact smul_comm _ _ _
  let const : H → L := fun a => borelLoopToRational F'[X, I] (Polynomial.C a)
  have hconst_eq : ∀ a : H,
      const a = ((1 : A) ⊗ₜ[MvPolynomial Bool ℂ] Polynomial.C a : L) := by
    intro a
    simp [const, borelLoopToRational_apply]
  have hconst_span : ∀ p : loop'[X, I],
      borelLoopToRational F'[X, I] p ∈ Submodule.span A (Set.range const) := by
    intro p
    rw [borelLoopToRational_apply, one_tmul_eq_sum_smul_constant F'[X, I] p]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    refine Submodule.subset_span ⟨p.coeff i, ?_⟩
    exact hconst_eq (p.coeff i)
  have hmem_span : ∀ w : L, w ∈ Submodule.span A (Set.range const) := by
    intro w
    induction w using TensorProduct.inductionOn with
    | add x y hx hy => exact Submodule.add_mem _ hx hy
    | tmul t p =>
      have h1 : (t ⊗ₜ[MvPolynomial Bool ℂ] p : L) =
          t • ((1 : A) ⊗ₜ[MvPolynomial Bool ℂ] p : L) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [h1]
      refine Submodule.smul_mem _ t ?_
      rw [one_tmul_eq_sum_smul_constant F'[X, I] p]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
      refine Submodule.subset_span ⟨p.coeff i, ?_⟩
      exact hconst_eq (p.coeff i)
  have hconst_b : ∀ (b : H), ∀ (v : L) (q : D'[X, I]) (mb : BulkMonomial'[degree]),
      bulkPairingConvolution degree Q par flip (fun q' m' => KM q' m' v)
          (fun q' m' => KM q' m' (const b)) q mb =
        if q = 0 ∧ mb = (0, ∅) then Q v (flip (const b)) else 0 := by
    intro b v q mb
    have hv : v ∈ Submodule.span A (Set.range const) := hmem_span v
    refine Submodule.span_induction
      (p := fun v _ => bulkPairingConvolution degree Q par flip (fun q' m' => KM q' m' v)
          (fun q' m' => KM q' m' (const b)) q mb =
        if q = 0 ∧ mb = (0, ∅) then Q v (flip (const b)) else 0) ?_ ?_ ?_ ?_ hv
    · intro x hx
      obtain ⟨a, rfl⟩ := hx
      exact hconst a b q mb
    · by_cases hc : q = 0 ∧ mb = (0, ∅)
      · rw [if_pos hc]
        simp [bulkPairingConvolution_def]
      · rw [if_neg hc]
        simp [bulkPairingConvolution_def]
    · intro x y _ _ hx hy
      rw [hleft_add]
      by_cases hc : q = 0 ∧ mb = (0, ∅)
      · rw [if_pos hc] at hx hy ⊢
        rw [hx, hy, map_add, LinearMap.add_apply]
      · rw [if_neg hc] at hx hy ⊢
        rw [hx, hy, add_zero]
    · intro a x _ hx
      rw [hleft_smul]
      by_cases hc : q = 0 ∧ mb = (0, ∅)
      · rw [if_pos hc] at hx ⊢
        rw [hx, hQ_smul_left]
      · rw [if_neg hc] at hx ⊢
        rw [hx, smul_zero]
  intro v p' q mb
  have hp : borelLoopToRational F'[X, I] p' ∈ Submodule.span A (Set.range const) :=
    hconst_span p'
  refine Submodule.span_induction
    (p := fun w _ => bulkPairingConvolution degree Q par flip (fun q' m' => KM q' m' v)
        (fun q' m' => KM q' m' w) q mb =
      if q = 0 ∧ mb = (0, ∅) then Q v (flip w) else 0) ?_ ?_ ?_ ?_ hp
  · intro x hx
    obtain ⟨b, rfl⟩ := hx
    exact hconst_b b v q mb
  · by_cases hc : q = 0 ∧ mb = (0, ∅)
    · rw [if_pos hc]
      simp [bulkPairingConvolution_def]
    · rw [if_neg hc]
      simp [bulkPairingConvolution_def]
  · intro x y _ _ hx hy
    rw [hright_add]
    by_cases hc : q = 0 ∧ mb = (0, ∅)
    · rw [if_pos hc] at hx hy ⊢
      rw [hx, hy, map_add, map_add]
    · rw [if_neg hc] at hx hy ⊢
      rw [hx, hy, add_zero]
  · intro a x _ hx
    rw [hright_smul]
    by_cases hc : q = 0 ∧ mb = (0, ∅)
    · rw [if_pos hc] at hx ⊢
      rw [hx, hflip_smul, hQ_smul_right]
    · rw [if_neg hc] at hx ⊢
      rw [hx, smul_zero]

end HodgeAtoms
