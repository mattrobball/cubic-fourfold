module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.word_sum
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.Ring.Int.Parity

public section

open scoped BigOperators

namespace HodgeAtoms.QRR

variable {S : Type*} [Ring S]

theorem prod_ofFn_zsmul : ∀ {m : ℕ} (c : Fin m → ℤ) (x : Fin m → S),
    (List.ofFn fun i => c i • x i).prod = (∏ i, c i) • (List.ofFn x).prod
  | 0, _, _ => by simp
  | m + 1, c, x => by
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, Fin.prod_univ_succ,
      prod_ofFn_zsmul (fun i => c i.succ) fun i => x i.succ, smul_mul_assoc, mul_smul_comm, smul_smul]

theorem wordProd_zsmul {m : ℕ} (e : Fin m → ℤ) (c : Fin m → ℤ) (x : Fin m → S) :
    wordProd e (fun i => c i • x i) = (∏ i, c i) • wordProd e x := by
  rw [wordProd_def, wordProd_def, prod_ofFn_zsmul, smul_comm]

/-- The signs of moving every coefficient past the classes of the earlier insertions, and past a
class of degree `a`. -/
theorem prod_ofFn_twist : ∀ {m : ℕ} (a : ℤ) (e : Fin m → ℤ) (x : Fin m → S),
    (List.ofFn fun j : Fin m => (if Odd (a + ∑ l : Fin m, if l < j then e l else 0) ∧ Odd (e j)
      then (-1 : ℤ) else 1) • x j).prod = (if Odd a then (-1 : ℤ) ^ oddCount e else 1) • wordProd e x
  | 0, a, e, x => by simp [wordProd_zero, oddCount_def]
  | m + 1, a, e, x => by
    have h0 : ∀ l : Fin (m + 1), ¬ l < 0 := fun l => Fin.not_lt_zero l
    have hs : ∀ j : Fin m, (a + ∑ l : Fin (m + 1), if l < j.succ then e l else 0) =
        (a + e 0) + ∑ l : Fin m, if l < j then e l.succ else 0 := by
      intro j
      rw [Fin.sum_univ_succ, ite_eq_left (Fin.succ_pos j), ← add_assoc]
      simp only [Fin.succ_lt_succ_iff]
    rw [List.ofFn_succ, List.prod_cons]
    simp only [hs, h0, ite_false, Finset.sum_const_zero, add_zero]
    rw [prod_ofFn_twist (a + e 0) (fun i => e i.succ) fun i => x i.succ]
    have hc := wordProd_cons (e 0) (fun i : Fin m => e i.succ) (x 0) fun i => x i.succ
    have he : (Fin.cons (e 0) (fun i : Fin m => e i.succ) : Fin (m + 1) → ℤ) = e :=
      Fin.cons_self_tail e
    have hx : (Fin.cons (x 0) (fun i : Fin m => x i.succ) : Fin (m + 1) → S) = x :=
      Fin.cons_self_tail x
    have ho := oddCount_cons (e 0) fun i : Fin m => e i.succ
    rw [he] at ho
    rw [he, hx] at hc
    rw [hc, ho, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul]
    congr 1
    by_cases ha : Odd a <;> by_cases hb : Odd (e 0)
    · have h1 : ¬ Odd (a + e 0) := by simp [Int.odd_add, ha, hb]
      simp only [ha, hb, h1, and_self, ite_true, ite_false, mul_one, pow_add, pow_one]
      rw [mul_assoc, ← mul_pow]
      simp
    · have h1 : Odd (a + e 0) := by
        rw [Int.odd_add]
        simpa [ha] using hb
      simp [ha, hb, h1]
    · have h1 : Odd (a + e 0) := by
        rw [Int.odd_add]
        simp only [ha, false_iff]
        exact Int.not_even_iff_odd.mpr hb
      simp [ha, hb, h1]
    · have h1 : ¬ Odd (a + e 0) := by
        rw [Int.odd_add]
        simp only [ha, false_iff, not_not]
        exact Int.not_odd_iff_even.mp hb
      simp [ha, hb, h1]

theorem wordProd_mem {P : ZMod 2 → AddSubgroup S} (hP : IsSuperParity P) :
    ∀ {m : ℕ} (e : Fin m → ℤ) (x : Fin m → S), (∀ i, x i ∈ P (e i)) →
      wordProd e x ∈ P ((∑ i, e i : ℤ) : ZMod 2)
  | 0, e, x, _ => by simpa [wordProd_zero] using hP.one_mem
  | m + 1, e, x, h => by
    have hc := wordProd_cons (e 0) (fun i : Fin m => e i.succ) (x 0) fun i => x i.succ
    have he : (Fin.cons (e 0) (fun i : Fin m => e i.succ) : Fin (m + 1) → ℤ) = e :=
      Fin.cons_self_tail e
    have hx : (Fin.cons (x 0) (fun i : Fin m => x i.succ) : Fin (m + 1) → S) = x :=
      Fin.cons_self_tail x
    rw [he, hx] at hc
    rw [hc, Fin.sum_univ_succ, Int.cast_add]
    exact zsmul_mem (hP.mul_mem _ _ _ _ (h 0)
      (wordProd_mem hP (fun i => e i.succ) (fun i => x i.succ) fun i => h i.succ)) _

end HodgeAtoms.QRR
