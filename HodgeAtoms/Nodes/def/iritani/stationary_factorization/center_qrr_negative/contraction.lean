module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Analysis.Complex.Basic
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.words.api
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.output_symmetry
import Mathlib.Tactic

public section
open scoped Classical
namespace HodgeAtoms

/-- Commute a finite output contraction with signed coefficient extraction.
Only values on the multiset of the requested monomial matter. -/
theorem descendantBulkCoefficient_contraction {J I H : Type} [LinearOrder J] [Fintype I]
    [AddCommGroup H] [Module ℚ H] (odd : J → Bool) (m : J →₀ ℕ)
    (A : H →ₗ[ℚ] ℂ) (F : List J → ℂ) (G : I → List J → H)
    (h : ∀ l : List J, (l : Multiset J) = m.toMultiset → F l = ∑ i, A (G i l)) :
    descendantBulkCoefficient odd m F = A (∑ i, descendantBulkCoefficient odd m (G i)) := by
  rw [map_sum]
  simp only [descendantBulkCoefficient_map]
  by_cases hr : ∃ j ∈ m.support, odd j = true ∧ 1 < m j
  · simp only [descendantBulkCoefficient_of_repeated odd m _ hr, Finset.sum_const_zero]
  simp only [descendantBulkCoefficient_eq_sum_words odd m _ hr]
  rw [← Finset.smul_sum, Finset.sum_comm (s := Finset.univ)]
  refine congrArg _ (Finset.sum_congr rfl fun l hl => ?_)
  have hm : (l : Multiset J) = m.toMultiset := by
    rw [Multiset.coe_eq_coe.mpr (List.mem_permutations.mp (List.mem_toFinset.mp hl)),
      Multiset.coe_toList]
  rw [h l hm, Finset.smul_sum]

/-- When the total degree including the last insertion is even, moving
the output past the input variables gives the sign of the output degree. -/
theorem terminal_odd_sign {J : Type} (deg : J → ℕ) (m : J →₀ ℕ)
    (l : List J) (hl : (l : Multiset J) = m.toMultiset) (k : ℕ)
    (h : ¬ Odd ((∑ i, deg (l.get i)) + k)) {R : Type} [Ring R] :
    (-1 : R) ^ (m.toMultiset.countP (fun j => decide (Odd (deg j)) = true) * k) =
      (-1 : R) ^ k := by
  have count : ∀ v : List J,
      (v : Multiset J).countP (fun j => decide (Odd (deg j)) = true) =
        (v.map fun j => if Odd (deg j) then 1 else 0).sum := by
    intro v
    rw [Multiset.coe_countP]
    simp only [decide_eq_true_eq]
    induction v with
    | nil => simp
    | cons a v ih =>
      by_cases ha : Odd (deg a) <;> simp [ha, ih, add_comm]
  have he : m.toMultiset.countP (fun j => decide (Odd (deg j)) = true) =
      QRR.oddCount (fun i => (deg (l.get i) : ℤ)) := by
    rw [← hl, count, QRR.oddCount_def, ← List.sum_ofFn]
    have eq : (fun i => if Odd (deg (l.get i) : ℤ) then 1 else 0 : Fin l.length → ℕ) =
        (fun j => if Odd (deg j) then 1 else 0) ∘ l.get := by
      funext i
      simp
    rw [eq, ← List.map_ofFn, List.ofFn_get]
  rw [he, neg_one_pow_eq_ite, neg_one_pow_eq_ite]
  have hp := QRR.odd_oddCount_iff (fun i => deg (l.get i))
  rw [Nat.odd_add] at h
  have hsign : Even (QRR.oddCount (fun i => (deg (l.get i) : ℤ)) * k) ↔ Even k := by
    rw [← Nat.not_odd_iff_even] at h
    rw [← Nat.not_odd_iff_even, Nat.odd_mul, hp, ← Nat.not_odd_iff_even]
    tauto
  simp only [hsign]

end HodgeAtoms
