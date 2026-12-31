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
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import Mathlib.LinearAlgebra.Basis.Defs
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.api
import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.unitarity_from_coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.unitarity_homogeneous_inputs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.inverse_kernel_reduction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_pairing_localization_formula.finite_support

public noncomputable section

open scoped BigOperators

namespace HodgeAtoms

open scoped Classical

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

local notation "Exp" => (Index' →₀ ℕ)
local notation "H[" X ", " I "]" => BorelCohomologyRing F'[X, I] ℂ

/-- A paired Laurent expansion for two individual loops suffices for localized
unitarity. The geometric coefficient identity supplies cancellation at every
nonidentity exponent. -/
theorem masterKernelUnitarity_of_geometric_expansion :
    let test := (algebraMap A (LocalizedBorelLoopCohomology PUnit.{1} ℂ)).toAddMonoidHom
    let embed := (Polynomial.aeval (R := ℂ) (borelLambda PUnit.{1} ℂ)).toRingHom.toAddMonoidHom
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    letI := effectiveCurveAntidiagonal (W'[X, I]).structureMap ω
    letI : Module (Polynomial ℂ) H[X, I] :=
      Module.compHom H[X, I] (Polynomial.aeval (R := ℂ) (borelLambda F'[X, I] ℂ)).toRingHom
    let K : D'[X, I] → Exp → L'[X, I] →ₗ[ℂ] L'[X, I] :=
      fun q u => (equivariantFundamentalSolutionCoefficient (W'[X, I])
        (masterTarget_action_coordinates g) degree bulk hbulk q u).restrictScalars ℂ
    let Q := masterLocalizedPairing X I r hr hcodim g
    let par := (localizedBorelLoopParity F'[X, I]).toLinearMap.restrictScalars ℂ
    let flip := (localizedBorelLoopFlip F'[X, I]).toLinearMap
    (∀ (L : ℕ) (basis : Module.Basis (Fin (L + 1)) (Polynomial ℂ) H[X, I])
      (deg : Fin (L + 1) → ℕ), basis 0 = 1 →
      (∀ j k, k ≠ deg j → (basis j) k = 0) →
      ∀ (B : H[X, I] ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H[X, I])
        (cor : D'[X, I] → ℕ → List H[X, I] → Module.Dual (Polynomial ℂ) H[X, I]),
      GeometricBorelFundamentalSolutionInputs (W'[X, I]) B cor →
      ∀ (u v : L'[X, I]) (x y : ℕ → H[X, I]) (s : ℕ),
      BorelLoopExpansionAtInfinity F'[X, I] ℂ u (fun k => if k ≤ 0 then x (-k).toNat else 0) →
      BorelLoopExpansionAtInfinity F'[X, I] ℂ v (fun k => if k ≤ 0 then y (-k).toNat else 0) →
      BorelLoopExpansionAtInfinity PUnit.{1} ℂ (test (Q ((par ^ s) u) (flip v)))
        (fun k => if k ≤ 0 then embed (∑ j ∈ Finset.range ((-k).toNat + 1),
          (-1 : Polynomial ℂ) ^ ((-k).toNat - j) *
          ∑ t, basis.repr (x j) t * (-1 : Polynomial ℂ) ^ ((deg t % 2) * s) *
            B (basis t) (y ((-k).toNat - j))) else 0)) →
    ∀ (v : L'[X, I]) (p : loop'[X, I]) (q : D'[X, I]) (m : BulkMonomial'[degree]),
      bulkPairingConvolution degree Q par flip
        (fun e u => K e (bulkIndexExponent (d := degree) u) v)
        (fun e u => K e (bulkIndexExponent (d := degree) u) (borelLoopToRational F'[X, I] p)) q m =
          if q = 0 ∧ m = (0, ∅) then Q v (flip (borelLoopToRational F'[X, I] p)) else 0 := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI := effectiveCurveAntidiagonal (W'[X, I]).structureMap ω
  letI : Module (Polynomial ℂ) H[X, I] :=
    Module.compHom H[X, I] (Polynomial.aeval (R := ℂ) (borelLambda F'[X, I] ℂ)).toRingHom
  intro test embed K Q par flip h
  obtain ⟨⟨N, b₀, deg₀, ⟨i, hi⟩, hb₀⟩, B, cor, hcor⟩ :=
    geometricBorelFundamentalSolutionRealization (W'[X, I]) (masterTarget_action_coordinates g)
  cases N with
  | zero => exact Fin.elim0 i
  | succ L =>
    let σ := Equiv.swap (0 : Fin (L + 1)) i
    let basis := b₀.reindex σ.symm
    let deg := deg₀ ∘ σ
    have hunit : basis 0 = 1 := by
      simp only [basis, Module.Basis.reindex_apply, Equiv.symm_symm, σ, Equiv.swap_apply_left, hi]
    have hbasis (t k) (hk : k ≠ deg t) : (basis t) k = 0 := by
      simp only [basis, Module.Basis.reindex_apply, Equiv.symm_symm]
      exact hb₀ (σ t) k hk
    let M := fun (a : H[X, I]) (na : ℕ) (d : D'[X, I]) (u : Exp) =>
      genusZeroFundamentalSolution B bulk (fun j => decide (Odd (degree j))) cor
        a (decide (na % 2 = 1)) d u
    have hexp (a : H[X, I]) (na : ℕ) (ha : ∀ k, k ≠ na → a k = 0) (d : D'[X, I]) (u : Exp) :
        BorelLoopExpansionAtInfinity F'[X, I] ℂ
          (K d u (borelLoopToRational F'[X, I] (Polynomial.C a)))
          (fun k => if k ≤ 0 then M a na d u (-k).toNat else 0) := by
      have hh := equivariantFundamentalSolutionCoefficient_atInfinity (W'[X, I])
        (masterTarget_action_coordinates g) degree bulk hbulk d u
      have hr := ((equivariantFundamentalSolutionCoefficientSpec_def
        (W'[X, I]) degree bulk d u _).mp hh).2 B cor hcor a na ha
      have ho : (fun j => decide (Odd (degree j))) =
          fun j => decide (degree j % 2 = 1) :=
        funext fun _ => decide_eq_decide.mpr Nat.odd_iff
      rw [borelLoopToRational_apply_one]
      rw [← ho] at hr
      exact hr
    refine masterKernelUnitarity_of_pairing_coefficients X I r hr hcodim g ω degree bulk hbulk ?_
    intro a b na nb ha hb q m hne
    let s := fun u : Exp => u.toMultiset.toList.countP fun i => decide (Odd (degree i))
    refine ⟨fun e u j k => ∑ t, basis.repr (M a na e.1 u.1 j) t *
      (-1 : Polynomial ℂ) ^ ((deg t % 2) * s u.2) * B (basis t) (M b nb e.2 u.2 k), ?_, ?_⟩
    · intro e _ u _
      exact h L basis deg hunit hbasis B cor hcor _ _ _ _ (s u.2)
        (hexp a na ha e.1 u.1) (hexp b nb hb e.2 u.2)
    intro N
    have hn : ¬(q = 0 ∧ bulkIndexExponent (d := degree) m = 0) :=
      fun hh => hne ⟨hh.1, bulkIndexExponent_injective degree (hh.2.trans bulkIndexExponent_zero.symm)⟩
    have hm (j : Index') (hj : Odd (degree j)) :
        bulkIndexExponent (d := degree) m j ≤ 1 := by
      have he := bulkIndexExponent_apply_odd degree m ⟨j,hj⟩
      exact he.le.trans (by split <;> simp)
    let idx : Fin ω.count := ⟨0, ω.count_pos⟩
    have Hsum := geometricBorelFSUnitarityCoeff_homogeneous_inputs (W'[X, I])
      (ω.lineBundle idx) (ω.lineBundle_ample idx) L basis deg hunit hbasis B cor hcor
      a b na nb ha hb q (bulkIndexExponent (d := degree) m) hn N degree hm bulk hbulk
    let ω' : AmpleRealDivisorClass (W'[X, I]).scheme :=
      ⟨1, one_pos, fun _ => ω.lineBundle idx, fun _ => ω.lineBundle_ample idx,
        fun _ => 1, fun _ => one_pos⟩
    have hh : effectiveCurveAntidiagonal (W'[X, I]).structureMap ω' =
        effectiveCurveAntidiagonal (W'[X, I]).structureMap ω := Subsingleton.elim _ _
    rw [hh] at Hsum
    dsimp only at Hsum
    dsimp only [M, s]
    refine Eq.trans ?_ Hsum
    refine Finset.sum_congr rfl fun e _ => ?_
    -- The two constructions infer different decidability instances for the
    -- label type. Both antidiagonals enumerate exactly the same splits.
    refine Finset.sum_congr ?_ ?_
    · exact congrFun (@Finset.HasAntidiagonal.congr Exp _ inferInstance
        (@Finsupp.instHasAntidiagonal Index' LinearOrder.toDecidableEq))
        (bulkIndexExponent (d := degree) m)
    · intro u _
      rfl

end HodgeAtoms
