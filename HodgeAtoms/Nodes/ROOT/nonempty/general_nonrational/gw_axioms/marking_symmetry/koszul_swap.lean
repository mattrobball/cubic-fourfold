module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

public section

namespace HodgeAtoms

/-- The exponent in `bulkKoszulSign w σ` is the cardinality of the set of contributing
pairs. -/
theorem bulkKoszulSign_exponent_card {m : ℕ} (w : Fin m → ℤ)
    (σ : Equiv.Perm (Fin m)) :
    (∑ x : Fin m, ∑ y : Fin m,
      if x < y ∧ Odd (w (σ x)) ∧ Odd (w (σ y)) ∧ σ y < σ x then (1 : ℕ) else 0) =
      (Finset.univ.filter (fun xy : Fin m × Fin m =>
        xy.1 < xy.2 ∧ Odd (w (σ xy.1)) ∧ Odd (w (σ xy.2)) ∧
          σ xy.2 < σ xy.1)).card := by
  rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]

/-- Swapping two neighbouring positions: the Koszul sign is `-1` exactly when both
weights there are odd. -/
theorem bulkKoszulSign_swap_adjacent {m : ℕ} (w : Fin m → ℤ) (a b : Fin m)
    (h : b.val = a.val + 1) :
    bulkKoszulSign w (Equiv.swap a b) =
      if Odd (w a) ∧ Odd (w b) then -1 else 1 := by
  classical
  have hσord : ∀ x y : Fin m, x < y → Equiv.swap a b y < Equiv.swap a b x →
      x = a ∧ y = b := by
    intro x y hxy hσyx
    by_cases hx0 : x = a
    · by_cases hy0 : y = b
      · exact ⟨hx0, hy0⟩
      · exfalso
        have hay : a < y := by rw [← hx0]; exact hxy
        have hy1 : y ≠ a := ne_of_gt hay
        have hσy : Equiv.swap a b y = y :=
          Equiv.swap_apply_of_ne_of_ne hy1 hy0
        have hσx : Equiv.swap a b x = b := by
          rw [hx0]; exact Equiv.swap_apply_left a b
        rw [hσy, hσx] at hσyx
        have h1 : a.val < y.val := hay
        have h2 : y.val < b.val := hσyx
        omega
    · by_cases hy0 : y = b
      · exfalso
        rw [hy0] at hxy hσyx
        have hx1 : x ≠ b := ne_of_lt hxy
        have hσy : Equiv.swap a b b = a := Equiv.swap_apply_right a b
        have hσx : Equiv.swap a b x = x := Equiv.swap_apply_of_ne_of_ne hx0 hx1
        rw [hσy, hσx] at hσyx
        have h1 : x.val < b.val := hxy
        have h2 : a.val < x.val := hσyx
        omega
      · exfalso
        by_cases hy0' : y = a
        · rw [hy0'] at hxy hσyx
          have hlt : a < b := by omega
          have hx1 : x ≠ b := ne_of_lt (hxy.trans hlt)
          have hσy : Equiv.swap a b a = b := Equiv.swap_apply_left a b
          have hσx : Equiv.swap a b x = x := Equiv.swap_apply_of_ne_of_ne hx0 hx1
          rw [hσy, hσx] at hσyx
          have h1 : x.val < a.val := hxy
          have h2 : b.val < x.val := hσyx
          omega
        · have hσy : Equiv.swap a b y = y := Equiv.swap_apply_of_ne_of_ne hy0' hy0
          by_cases hx1 : x = b
          · rw [hx1] at hxy hσyx
            have hσx : Equiv.swap a b b = a := Equiv.swap_apply_right a b
            rw [hσy, hσx] at hσyx
            have h1 : b.val < y.val := hxy
            have h2 : y.val < a.val := hσyx
            omega
          · have hσx : Equiv.swap a b x = x := Equiv.swap_apply_of_ne_of_ne hx0 hx1
            rw [hσy, hσx] at hσyx
            exact absurd hσyx (not_lt.mpr (le_of_lt hxy))
  by_cases hodd : Odd (w a) ∧ Odd (w b)
  · have hfilter : Finset.univ.filter (fun xy : Fin m × Fin m =>
        xy.1 < xy.2 ∧ Odd (w (Equiv.swap a b xy.1)) ∧ Odd (w (Equiv.swap a b xy.2)) ∧
          Equiv.swap a b xy.2 < Equiv.swap a b xy.1) = {(a, b)} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Prod.mk.injEq]
      constructor
      · rintro ⟨hxy, -, -, hσyx⟩
        exact hσord x y hxy hσyx
      · rintro ⟨hx0, hy0⟩
        rw [hx0, hy0]
        refine ⟨by omega, ?_, ?_, ?_⟩
        · rw [Equiv.swap_apply_left]; exact hodd.2
        · rw [Equiv.swap_apply_right]; exact hodd.1
        · rw [Equiv.swap_apply_left, Equiv.swap_apply_right]; omega
    unfold bulkKoszulSign
    rw [bulkKoszulSign_exponent_card, hfilter, Finset.card_singleton, if_pos hodd]
    simp
  · have hfilter : Finset.univ.filter (fun xy : Fin m × Fin m =>
        xy.1 < xy.2 ∧ Odd (w (Equiv.swap a b xy.1)) ∧ Odd (w (Equiv.swap a b xy.2)) ∧
          Equiv.swap a b xy.2 < Equiv.swap a b xy.1) = ∅ := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      rintro ⟨hxy, hxodd, hyodd, hσyx⟩
      obtain ⟨hx0, hy0⟩ := hσord x y hxy hσyx
      rw [hx0] at hxodd
      rw [hy0] at hyodd
      rw [Equiv.swap_apply_left] at hxodd
      rw [Equiv.swap_apply_right] at hyodd
      exact hodd ⟨hyodd, hxodd⟩
    unfold bulkKoszulSign
    rw [bulkKoszulSign_exponent_card, hfilter, Finset.card_empty, if_neg hodd]
    simp

/-- Swapping two distinct positions of odd weight: the Koszul sign is `-1`. -/
theorem bulkKoszulSign_swap_eq_neg {m : ℕ} (w : Fin m → ℤ) (a b : Fin m)
    (hab : a ≠ b) (ha : Odd (w a)) (hb : Odd (w b)) :
    bulkKoszulSign w (Equiv.swap a b) = -1 := by
  classical
  have hm : ∀ a b : Fin m, a < b → Odd (w a) → Odd (w b) →
      bulkKoszulSign w (Equiv.swap a b) = -1 := by
    intro a b hlt ha hb
    have hfilter : Finset.univ.filter (fun xy : Fin m × Fin m =>
        xy.1 < xy.2 ∧ Odd (w (Equiv.swap a b xy.1)) ∧ Odd (w (Equiv.swap a b xy.2)) ∧
          Equiv.swap a b xy.2 < Equiv.swap a b xy.1) =
        {(a, b)} ∪ ({a} ×ˢ (Finset.univ.filter (fun x => a < x ∧ x < b ∧ Odd (w x)))) ∪ ((Finset.univ.filter (fun x => a < x ∧ x < b ∧ Odd (w x))) ×ˢ {b}) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_singleton, Finset.mem_product, Prod.mk.injEq]
      constructor
      · rintro ⟨hxy, hxodd, hyodd, hσyx⟩
        by_cases hx0 : x = a
        · by_cases hy0 : y = b
          · rw [hx0, hy0]
            exact Or.inl (Or.inl ⟨rfl, rfl⟩)
          · have hay : a < y := by rw [← hx0]; exact hxy
            have hy1 : y ≠ a := ne_of_gt hay
            have hσy : Equiv.swap a b y = y := Equiv.swap_apply_of_ne_of_ne hy1 hy0
            have hσx : Equiv.swap a b x = b := by
              rw [hx0]; exact Equiv.swap_apply_left a b
            rw [hσy, hσx] at hσyx
            rw [hσy] at hyodd
            refine Or.inl (Or.inr ⟨hx0, ?_⟩)
            exact ⟨hay, hσyx, hyodd⟩
        · by_cases hy0 : y = b
          · have hx1 : x ≠ b := by
              rw [hy0] at hxy
              exact ne_of_lt hxy
            have hσy : Equiv.swap a b y = a := by
              rw [hy0]; exact Equiv.swap_apply_right a b
            have hσx : Equiv.swap a b x = x := Equiv.swap_apply_of_ne_of_ne hx0 hx1
            rw [hσy, hσx] at hσyx
            rw [hσx] at hxodd
            refine Or.inr ⟨?_, hy0⟩
            exact ⟨hσyx, by rw [← hy0]; exact hxy, hxodd⟩
          · exfalso
            by_cases hy0' : y = a
            · rw [hy0'] at hxy hσyx
              have hx1 : x ≠ b := ne_of_lt (hxy.trans hlt)
              have hσy : Equiv.swap a b a = b := Equiv.swap_apply_left a b
              have hσx : Equiv.swap a b x = x := Equiv.swap_apply_of_ne_of_ne hx0 hx1
              rw [hσy, hσx] at hσyx
              have h1 : x.val < a.val := hxy
              have h2 : b.val < x.val := hσyx
              have h3 : a.val < b.val := hlt
              omega
            · have hσy : Equiv.swap a b y = y := Equiv.swap_apply_of_ne_of_ne hy0' hy0
              by_cases hx1 : x = b
              · rw [hx1] at hxy hσyx
                have hσx : Equiv.swap a b b = a := Equiv.swap_apply_right a b
                rw [hσy, hσx] at hσyx
                have h1 : b.val < y.val := hxy
                have h2 : y.val < a.val := hσyx
                have h3 : a.val < b.val := hlt
                omega
              · have hσx : Equiv.swap a b x = x := Equiv.swap_apply_of_ne_of_ne hx0 hx1
                rw [hσy, hσx] at hσyx
                exact absurd hσyx (not_lt.mpr (le_of_lt hxy))
      · intro hdis
        refine Or.elim hdis (fun h => ?_) (fun h => ?_)
        · refine Or.elim h (fun h => ?_) (fun h => ?_)
          · obtain ⟨hx0, hy0⟩ := h
            rw [hx0, hy0]
            refine ⟨hlt, ?_, ?_, ?_⟩
            · rw [Equiv.swap_apply_left]; exact hb
            · rw [Equiv.swap_apply_right]; exact ha
            · rw [Equiv.swap_apply_left, Equiv.swap_apply_right]; exact hlt
          · obtain ⟨hx0, hmy⟩ := h
            rw [hx0]
            obtain ⟨h1, h2, h3⟩ := hmy
            have hy1 : y ≠ a := ne_of_gt h1
            have hy2 : y ≠ b := ne_of_lt h2
            refine ⟨h1, ?_, ?_, ?_⟩
            · rw [Equiv.swap_apply_left]; exact hb
            · rw [Equiv.swap_apply_of_ne_of_ne hy1 hy2]; exact h3
            · rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hy1 hy2]; exact h2
        · obtain ⟨hmx, hy0⟩ := h
          rw [hy0]
          obtain ⟨h1, h2, h3⟩ := hmx
          have hx1 : x ≠ a := ne_of_gt h1
          have hx2 : x ≠ b := ne_of_lt h2
          refine ⟨h2, ?_, ?_, ?_⟩
          · rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2]; exact h3
          · rw [Equiv.swap_apply_right]; exact ha
          · rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hx1 hx2]; exact h1
    have d1 : Disjoint ({a} ×ˢ (Finset.univ.filter (fun x => a < x ∧ x < b ∧ Odd (w x)))) ((Finset.univ.filter (fun x => a < x ∧ x < b ∧ Odd (w x))) ×ˢ {b}) := by
      rw [Finset.disjoint_left]
      rintro ⟨x, y⟩ hp1 hp2
      simp only [Finset.mem_product, Finset.mem_singleton] at hp1 hp2
      have hlt1 : a < x := by
        have hmem := hp2.1
        rw [Finset.mem_filter] at hmem
        exact hmem.2.1
      rw [hp1.1] at hlt1
      exact lt_irrefl a hlt1
    have d2 : Disjoint {(a, b)} ((Finset.univ.filter (fun x => a < x ∧ x < b ∧ Odd (w x))) ×ˢ {b}) := by
      rw [Finset.disjoint_singleton_left]
      intro hmem
      rw [Finset.mem_product] at hmem
      have hmem1 := hmem.1
      rw [Finset.mem_filter] at hmem1
      exact lt_irrefl a hmem1.2.1
    have d3 : Disjoint {(a, b)} ({a} ×ˢ (Finset.univ.filter (fun x => a < x ∧ x < b ∧ Odd (w x)))) := by
      rw [Finset.disjoint_singleton_left]
      intro hmem
      rw [Finset.mem_product] at hmem
      have hmem2 := hmem.2
      rw [Finset.mem_filter] at hmem2
      exact lt_irrefl b hmem2.2.2.1
    have hexp : (Finset.univ.filter (fun xy : Fin m × Fin m =>
        xy.1 < xy.2 ∧ Odd (w (Equiv.swap a b xy.1)) ∧ Odd (w (Equiv.swap a b xy.2)) ∧
          Equiv.swap a b xy.2 < Equiv.swap a b xy.1)).card = 2 * (Finset.univ.filter (fun x => a < x ∧ x < b ∧ Odd (w x))).card + 1 := by
      rw [hfilter, Finset.card_union_of_disjoint
        (Finset.disjoint_union_left.mpr ⟨d2, d1⟩),
        Finset.card_union_of_disjoint d3]
      simp only [Finset.card_singleton, Finset.card_product, one_mul, mul_one]
      ring
    unfold bulkKoszulSign
    rw [bulkKoszulSign_exponent_card, hexp, pow_succ, pow_mul,
      show ((-1 : ℤ)) ^ 2 = 1 from by decide, one_pow, one_mul]
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · exact hm a b hlt ha hb
  · rw [Equiv.swap_comm]
    exact hm b a hlt hb ha

/-- Extending a permutation by fixing the last point does not change the Koszul sign,
when the weights on the old points are unchanged. -/
theorem bulkKoszulSign_snoc_extend {m : ℕ} (w : Fin m → ℤ) (w' : Fin (m + 1) → ℤ)
    (σ : Equiv.Perm (Fin m)) (σ' : Equiv.Perm (Fin (m + 1)))
    (hw' : ∀ j, w' j.castSucc = w j) (hσ' : ∀ j, σ' j.castSucc = (σ j).castSucc)
    (hlast : σ' (Fin.last m) = Fin.last m) :
    bulkKoszulSign w' σ' = bulkKoszulSign w σ := by
  classical
  unfold bulkKoszulSign
  congr 1
  rw [Fin.sum_univ_castSucc]
  have hlast0 : (∑ y' : Fin (m + 1),
      if Fin.last m < y' ∧ Odd (w' (σ' (Fin.last m))) ∧ Odd (w' (σ' y')) ∧
        σ' y' < σ' (Fin.last m) then (1 : ℕ) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro y' _
    exact if_neg (fun h => (not_lt.mpr (Fin.le_last y')) h.1)
  rw [hlast0, add_zero]
  apply Finset.sum_congr rfl
  intro x _
  rw [Fin.sum_univ_castSucc]
  have hlast' : (if x.castSucc < Fin.last m ∧ Odd (w' (σ' x.castSucc)) ∧
      Odd (w' (σ' (Fin.last m))) ∧ σ' (Fin.last m) < σ' x.castSucc
      then (1 : ℕ) else 0) = 0 := by
    apply if_neg
    rintro ⟨-, -, -, hlt⟩
    rw [hlast, hσ' x] at hlt
    exact (not_lt.mpr (Fin.le_last _)) hlt
  rw [hlast', add_zero]
  apply Finset.sum_congr rfl
  intro y _
  simp only [hw', hσ' y, hσ' x, Fin.castSucc_lt_castSucc_iff]

end HodgeAtoms
