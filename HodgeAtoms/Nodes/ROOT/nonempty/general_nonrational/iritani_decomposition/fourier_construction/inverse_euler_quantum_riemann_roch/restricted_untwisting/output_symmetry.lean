module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.output_flow
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Option
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.BigOperators.Ring.Nat

public section

open scoped BigOperators

namespace HodgeAtoms.QRR

/-- A permutation extended by a fixed last point. -/
theorem exists_perm_snoc {m : ℕ} (σ : Equiv.Perm (Fin m)) : ∃ σ' : Equiv.Perm (Fin (m + 1)),
    (∀ i, σ' (Fin.castSucc i) = Fin.castSucc (σ i)) ∧ σ' (Fin.last m) = Fin.last m := by
  refine ⟨finSuccEquivLast.trans ((Equiv.optionCongr σ).trans finSuccEquivLast.symm),
    fun i => ?_, ?_⟩ <;> simp

theorem snoc_comp_perm {α : Type*} {m : ℕ} (σ : Equiv.Perm (Fin m)) (σ' : Equiv.Perm (Fin (m + 1)))
    (h : ∀ i, σ' (Fin.castSucc i) = Fin.castSucc (σ i)) (hl : σ' (Fin.last m) = Fin.last m)
    (w : Fin m → α) (o : α) :
    (Fin.snoc (α := fun _ => α) w o : Fin (m + 1) → α) ∘ σ' = Fin.snoc (α := fun _ => α) (w ∘ σ) o := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [Function.comp_apply, hl, Fin.snoc_last]
  · simp only [Function.comp_apply, h, Fin.snoc_castSucc]

/-- Fixing a last point does not change the Koszul sign of a permutation. -/
theorem bulkKoszulSign_snoc {m : ℕ} (σ : Equiv.Perm (Fin m)) (σ' : Equiv.Perm (Fin (m + 1)))
    (h : ∀ i, σ' (Fin.castSucc i) = Fin.castSucc (σ i)) (hl : σ' (Fin.last m) = Fin.last m)
    (e : Fin (m + 1) → ℤ) :
    bulkKoszulSign e σ' = bulkKoszulSign (fun i : Fin m => e (Fin.castSucc i)) σ := by
  unfold bulkKoszulSign
  congr 1
  rw [Fin.sum_univ_castSucc]
  have h1 : ∀ b : Fin (m + 1), ¬ (Fin.last m < b) := fun b => not_lt.mpr (Fin.le_last b)
  have h2 : ∀ a : Fin m, ¬ (Fin.last m < Fin.castSucc a) := fun a => h1 _
  simp only [Fin.sum_univ_castSucc, h, hl, h1, h2, false_and, and_false, ite_false,
    Finset.sum_const_zero, add_zero, Fin.castSucc_lt_castSucc_iff]

theorem odd_oddCount_iff {m : ℕ} (e : Fin m → ℕ) :
    Odd (oddCount fun i => (e i : ℤ)) ↔ Odd (∑ i, e i) := by
  rw [oddCount_def, Finset.odd_sum_iff_odd_card_odd, Finset.odd_sum_iff_odd_card_odd]
  have h : ∀ i, Odd (if Odd (e i : ℤ) then 1 else 0 : ℕ) ↔ Odd (e i) := fun i => by
    by_cases h : Odd (e i) <;> simp [h]
  simp only [h]

variable {A : Type*} [CommRing A] {I : Type*} [Fintype I] {Γ : Type*} (deg : I → ℕ)
  (γ : I → I → Polynomial A) (c : ∀ n, Γ → (Fin n → I) → (Fin n → ℕ) → Polynomial A)

theorem outputCorrelator_symm
    (hc : ∀ n d (w : Fin n → I) (k : Fin n → ℕ) (σ : Equiv.Perm (Fin n)),
      c n d (w ∘ σ) (k ∘ σ) = bulkKoszulSign (fun i => (deg (w i) : ℤ)) σ • c n d w k)
    (n : ℕ) (d : Γ) (w : Fin n → I) (k : Fin n → ℕ) (o : ℕ × I) (σ : Equiv.Perm (Fin n)) :
    outputCorrelator deg γ c n d (w ∘ σ) (k ∘ σ) o =
      bulkKoszulSign (fun i => (deg (w i) : ℤ)) σ • outputCorrelator deg γ c n d w k o := by
  obtain ⟨σ', h, hl⟩ := exists_perm_snoc σ
  rw [outputCorrelator_def, outputCorrelator_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← snoc_comp_perm σ σ' h hl w e, ← snoc_comp_perm σ σ' h hl k o.1, hc,
    bulkKoszulSign_snoc σ σ' h hl]
  simp only [Fin.snoc_castSucc, mul_smul_comm]

theorem outputCorrelator_parity
    (hc : ∀ n d (w : Fin n → I) (k : Fin n → ℕ), Odd (∑ i, deg (w i)) → c n d w k = 0)
    (hγ : ∀ b e, γ b e ≠ 0 → (Odd (deg b) ↔ Odd (deg e)))
    (n : ℕ) (d : Γ) (w : Fin n → I) (k : Fin n → ℕ) (o : ℕ × I)
    (h : outputCorrelator deg γ c n d w k o ≠ 0) :
    Odd (oddCount fun i => (deg (w i) : ℤ)) ↔ Odd ((deg o.2 : ℕ) : ℤ) := by
  rw [outputCorrelator_def] at h
  obtain ⟨e, _, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 : γ o.2 e ≠ 0 := fun h' => he (by rw [h', zero_mul, mul_zero])
  have h2 : ¬ Odd (∑ i, deg ((Fin.snoc (α := fun _ => I) w e : Fin (n + 1) → I) i)) := fun h' =>
    he (by rw [hc _ _ _ _ h', mul_zero, mul_zero])
  rw [Fin.sum_univ_castSucc] at h2
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Nat.odd_add, not_iff, Nat.not_even_iff_odd] at h2
  rw [odd_oddCount_iff fun i => deg (w i), Int.odd_natCast, hγ _ _ h1]
  rw [← Nat.not_even_iff_odd (n := deg e)]
  tauto

theorem outputCorrelator_eq_zero (n : ℕ) (d : Γ) (w : Fin n → I) (k : Fin n → ℕ) (o : ℕ × I)
    (h : ∀ v, c (n + 1) d v (Fin.snoc (α := fun _ => ℕ) k o.1) = 0) :
    outputCorrelator deg γ c n d w k o = 0 := by
  rw [outputCorrelator_def]
  exact Finset.sum_eq_zero fun e _ => by rw [h, mul_zero, mul_zero]

theorem outputCorrelator_eval (x : A) (n : ℕ) (d : Γ) (w : Fin n → I) (k : Fin n → ℕ) (o : ℕ × I) :
    (outputCorrelator deg γ c n d w k o).eval x = ∑ e, (-1) ^ deg e * ((γ o.2 e).eval x *
      (c (n + 1) d (Fin.snoc (α := fun _ => I) w e) (Fin.snoc (α := fun _ => ℕ) k o.1)).eval x) := by
  rw [outputCorrelator_def, Polynomial.eval_finsetSum]
  simp

end HodgeAtoms.QRR
