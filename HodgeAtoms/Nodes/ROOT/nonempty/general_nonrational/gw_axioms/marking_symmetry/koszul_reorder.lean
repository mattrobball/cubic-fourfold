module

public import Mathlib.Data.List.Sort
public import Mathlib.Data.List.FinRange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign

@[expose] public section

namespace HodgeAtoms

/-- Counting the entries of `List.ofFn f` that satisfy `p` is a sum of indicators over `Fin m`. -/
theorem countP_ofFn_eq_sum {α : Type*} (p : α → Bool) :
    ∀ {m : ℕ} (f : Fin m → α),
      (List.ofFn f).countP p = ∑ i : Fin m, if p (f i) then 1 else 0
  | 0, _ => by simp
  | m + 1, f => by
    rw [List.ofFn_succ, List.countP_cons, Fin.sum_univ_succ, countP_ofFn_eq_sum p]
    simp [add_comm]

/-- The Koszul sign of `ℓ₀, ℓ₁, …, ℓₘ` is the sign of moving `ℓ₀` past the later odd labels smaller
than it, times the Koszul sign of the tail. -/
theorem bulkKoszulSign_succ {J : Type*} [LinearOrder J] (w : J → ℤ) {m : ℕ}
    (ℓ : Fin (m + 1) → J) :
    bulkKoszulSign w ℓ =
      (-1) ^ ((List.ofFn fun i : Fin m => ℓ i.succ).countP
        fun y => decide (Odd (w (ℓ 0)) ∧ Odd (w y) ∧ y < ℓ 0)) *
        bulkKoszulSign w (fun i : Fin m => ℓ i.succ) := by
  unfold bulkKoszulSign
  rw [← pow_add, countP_ofFn_eq_sum]
  congr 1
  rw [Fin.sum_univ_succ]
  congr 1
  · rw [Fin.sum_univ_succ]
    simp [Fin.succ_pos]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fin.sum_univ_succ]
    simp [Fin.succ_lt_succ_iff]

/-- Inserting one factor into a sorted product of graded-commuting elements costs one sign for each
smaller odd factor it passes when the factor itself is odd. -/
theorem koszul_mul_prod_orderedInsert {A J : Type*} [Ring A] [LinearOrder J]
    (w : J → ℤ) (c : J → A)
    (hc : ∀ x y, c x * c y = (if Odd (w x) ∧ Odd (w y) then (-1 : ℤ) else 1) • (c y * c x))
    (x : J) (s : List J) (hs : s.Pairwise (· ≤ ·)) :
    c x * (s.map c).prod =
      ((-1 : ℤ) ^ s.countP (fun y => decide (Odd (w x) ∧ Odd (w y) ∧ y < x))) •
        ((s.orderedInsert (· ≤ ·) x).map c).prod := by
  induction s with
  | nil => simp
  | cons y t ih =>
    rw [List.pairwise_cons] at hs
    obtain ⟨hy, ht⟩ := hs
    by_cases hxy : x ≤ y
    · have hzero : (y :: t).countP (fun z => decide (Odd (w x) ∧ Odd (w z) ∧ z < x)) = 0 := by
        rw [List.countP_eq_zero]
        intro z hz
        have hxz : x ≤ z := by
          rcases List.mem_cons.mp hz with rfl | hz
          · exact hxy
          · exact hxy.trans (hy z hz)
        simp [not_lt.mpr hxz]
      have hins : (y :: t).orderedInsert (· ≤ ·) x = x :: y :: t := by
        simp [List.orderedInsert_cons, hxy]
      rw [hzero, hins]
      simp
    · have hlt : y < x := not_le.mp hxy
      have hins : (y :: t).orderedInsert (· ≤ ·) x = y :: t.orderedInsert (· ≤ ·) x := by
        simp [List.orderedInsert_cons, hxy]
      rw [hins, List.map_cons, List.map_cons, List.prod_cons,
        List.prod_cons, ← mul_assoc, hc x y, smul_mul_assoc, mul_assoc, ih ht, mul_smul_comm,
        smul_smul, List.countP_cons]
      congr 1
      by_cases hodd : Odd (w x) ∧ Odd (w y)
      · simp [hodd, hlt, pow_succ, mul_comm]
      · have hdec : ¬ (Odd (w x) ∧ Odd (w y) ∧ y < x) := fun h => hodd ⟨h.1, h.2.1⟩
        simp [hodd, hdec]

/-- A product of graded-commuting elements listed by `ℓ` equals the Koszul sign of `ℓ` times the
product listed in sorted order. -/
theorem list_prod_ofFn_koszul {A J : Type*} [Ring A] [LinearOrder J]
    (w : J → ℤ) (c : J → A)
    (hc : ∀ x y, c x * c y = (if Odd (w x) ∧ Odd (w y) then (-1 : ℤ) else 1) • (c y * c x)) :
    ∀ {m : ℕ} (ℓ : Fin m → J),
      (List.ofFn fun i => c (ℓ i)).prod =
        bulkKoszulSign w ℓ • (((List.ofFn ℓ).insertionSort (· ≤ ·)).map c).prod
  | 0, ℓ => by simp [bulkKoszulSign]
  | m + 1, ℓ => by
    rw [List.ofFn_succ, List.prod_cons, list_prod_ofFn_koszul w c hc (fun i : Fin m => ℓ i.succ),
      mul_smul_comm,
      koszul_mul_prod_orderedInsert w c hc (ℓ 0) _ (List.pairwise_insertionSort _ _), smul_smul,
      bulkKoszulSign_succ w ℓ, List.ofFn_succ (f := ℓ), List.insertionSort_cons,
      (List.perm_insertionSort (· ≤ ·) (List.ofFn fun i : Fin m => ℓ i.succ)).countP_eq]
    rw [mul_comm]

/-- Permuting a product of graded-commuting elements multiplies it by the Koszul sign. -/
theorem list_prod_ofFn_perm_koszul {A : Type*} [Ring A] {m : ℕ}
    (w : Fin m → ℤ) (c : Fin m → A)
    (hc : ∀ x y, c x * c y = (if Odd (w x) ∧ Odd (w y) then (-1 : ℤ) else 1) • (c y * c x))
    (σ : Equiv.Perm (Fin m)) :
    (List.ofFn fun i => c (σ i)).prod = bulkKoszulSign w σ • (List.ofFn c).prod := by
  have hsort : (List.ofFn σ).insertionSort (· ≤ ·) = List.finRange m := by
    refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (List.pairwise_insertionSort _ _)
      (List.pairwise_le_finRange m) ?_
    refine (List.perm_insertionSort _ _).trans ?_
    simpa [List.ofFn_id] using Equiv.Perm.ofFn_comp_perm σ (id : Fin m → Fin m)
  rw [list_prod_ofFn_koszul w c hc σ, hsort, List.ofFn_eq_map (f := c)]

end HodgeAtoms
