module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_ops
public import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_shift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.child4
import Mathlib.Algebra.Module.Submodule.EqLocus
public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped MonObj

namespace HodgeAtoms

set_option quotPrecheck false
set_option linter.style.haveILetI false

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "W[" X "," I "]" => masterEquivariantTarget X I
local notation "F[" X "," I "]" => ComplexPoint (W[X, I]).over
local notation "L[" X "," I "]" => LocalizedBorelLoopCohomology F[X, I] ℂ
variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

/-- Moving any number of parity signs through a homogeneous operator of even degree. -/
theorem localizedBorelLoopParity_pow_even_shift
    (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (C : LocalizedBorelLoopCohomology Y ℂ →ₗ[ℂ] LocalizedBorelLoopCohomology Y ℂ)
    (k : ℤ) (hk : Even k)
    (hC : ∀ d u, u ∈ localizedBorelLoopDegree Y ℂ d →
      C u ∈ localizedBorelLoopDegree Y ℂ (d + k))
    (n : ℕ) (v : LocalizedBorelLoopCohomology Y ℂ) :
    (((localizedBorelLoopParity Y).toLinearMap.restrictScalars ℂ) ^ n) (C v) =
      C ((localizedBorelLoopParity Y)^[n] v) := by
  let par := (localizedBorelLoopParity Y).toLinearMap.restrictScalars ℂ
  have hcomm : ∀ x, localizedBorelLoopParity Y (C x) = C (localizedBorelLoopParity Y x) := by
    let S := LinearMap.eqLocus (par.comp C) (C.comp par)
    have hdeg : ∀ d, localizedBorelLoopDegree Y ℂ d ≤ S := by
      intro d u hu
      change localizedBorelLoopParity Y (C u) = C (localizedBorelLoopParity Y u)
      rw [localizedBorelLoopParity_of_mem_degree Y _ _ (hC d u hu),
        localizedBorelLoopParity_of_mem_degree Y _ _ hu]
      simp only [Int.even_add, hk, iff_true]
      split
      · rfl
      · exact (map_neg C u).symm
    have hs : ⨆ d, localizedBorelLoopDegree Y ℂ d ≤ S := iSup_le hdeg
    rw [(localizedBorelLoopDegree_isInternal Y ℂ).submodule_iSup_eq_top] at hs
    exact fun x => show x ∈ S from hs Submodule.mem_top
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Function.iterate_succ_apply']
    change localizedBorelLoopParity Y ((par ^ n) (C v)) = _
    change (par ^ n) (C v) = _ at ih
    rw [ih, hcomm]

/-- The three component operators preserve parity at every shift order. -/
theorem masterBulkShiftComponent_parity (ω : AmpleRealDivisorClass (W[X, I]).scheme) (k : ℤ) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    let C : Fin 3 → (L[X, I] →ₗ[ℂ] L[X, I]) :=
      ![masterBulkShiftComponentX X I r hr hcodim g k,
        masterBulkShiftComponentZ X I r hr hcodim g k,
        masterBulkShiftComponentXt X I r hr hcodim g k]
    ∀ (j : Fin 3) (n : ℕ) (u : L[X, I]),
      (((localizedBorelLoopParity F[X, I]).toLinearMap.restrictScalars ℂ) ^ n) (C j u) =
        C j ((localizedBorelLoopParity F[X, I])^[n] u) := by
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  refine fun j n u => ?_
  fin_cases j
  · exact localizedBorelLoopParity_pow_even_shift F[X, I]
      (masterBulkShiftComponentX X I r hr hcodim g k) (-2 * k) ⟨-k, by ring⟩
      (masterBulkShiftComponentX_mem_degree X I r hr hcodim g ω (fun _ => 0) k) n u
  · exact localizedBorelLoopParity_pow_even_shift F[X, I]
      (masterBulkShiftComponentZ X I r hr hcodim g k) (2 * k - 2 * k * (r : ℤ))
      ⟨k - k * (r : ℤ), by ring⟩
      (masterBulkShiftComponentZ_mem_degree X I r hr hcodim g ω (fun _ => 0) k) n u
  · exact localizedBorelLoopParity_pow_even_shift F[X, I]
      (masterBulkShiftComponentXt X I r hr hcodim g k) (2 * k) ⟨k, by ring⟩
      (masterBulkShiftComponentXt_mem_degree X I r hr hcodim g ω (fun _ => 0) k) n u

end HodgeAtoms
