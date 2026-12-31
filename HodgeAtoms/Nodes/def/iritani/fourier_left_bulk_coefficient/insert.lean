module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient
public import Mathlib.Data.Finsupp.Multiset
import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient.api
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.sorted
import Mathlib.Data.List.Permutation
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Multiset.Count
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import TauCeti.Data.Multiset.Sort

public section

namespace HodgeAtoms

/-- Inserting one bulk letter into a graded-symmetric evaluation: the left-derivative
coefficient at `m + e_i` is the sign `(-1)` to the number of odd letters of `m` when
`i` is odd, times the bulk coefficient at `m` of the evaluation with `i` put first. -/
theorem fourierLeft_insert_descendantBulkCoefficient {I R : Type*} [LinearOrder I]
    [AddCommGroup R] [Module ℚ R] (odd : I → Bool) (C : List I → R)
    (hsym : ∀ (l₁ : List I) (x y : I) (l₂ : List I),
      C (l₁ ++ x :: y :: l₂) =
        ((-1 : ℚ) ^ (if odd x = true ∧ odd y = true then 1 else 0)) •
          C (l₁ ++ y :: x :: l₂))
    (i : I) (m : I →₀ ℕ) :
    ((fourierLeftBulkCoefficient (fun k => if odd k then (1 : ℤ) else 0) i m : ℤ) : ℚ) •
        descendantBulkCoefficient odd (m + Finsupp.single i (1 : ℕ)) C =
      ((-1 : ℚ) ^ (if odd i = true then
          m.toMultiset.countP (fun j => odd j = true) else 0)) •
        descendantBulkCoefficient odd m (fun w => C (i :: w)) := by
  classical
  -- Moving the front letter rightwards into a sorted list.
  have hmove : ∀ (s : List I), s.Pairwise (· ≤ ·) → ∀ (x : I) (p : List I),
      C (p ++ x :: s) =
        ((-1 : ℚ) ^ (if odd x = true then
          s.countP (fun y => odd y && decide (y < x)) else 0)) •
          C (p ++ s.orderedInsert (· ≤ ·) x) := by
    intro s
    induction s with
    | nil =>
      intro _ x p
      simp
    | cons y t ih =>
      intro hs x p
      rw [List.pairwise_cons] at hs
      obtain ⟨hy, ht⟩ := hs
      by_cases hxy : x ≤ y
      · have hins : (y :: t).orderedInsert (· ≤ ·) x = x :: y :: t := by
          simp [List.orderedInsert_cons, hxy]
        rw [hins]
        have hcount0 : (y :: t).countP (fun z => odd z && decide (z < x)) = 0 := by
          rw [List.countP_eq_zero]
          intro z hz
          have hzx : ¬ z < x := by
            rcases List.mem_cons.mp hz with rfl | hz
            · exact not_lt.mpr hxy
            · exact not_lt.mpr (hxy.trans (hy z hz))
          simp [hzx]
        simp [hcount0]
      · have hlt : y < x := not_le.mp hxy
        have hins : (y :: t).orderedInsert (· ≤ ·) x = y :: t.orderedInsert (· ≤ ·) x := by
          simp [List.orderedInsert_cons, hxy]
        rw [hsym p x y t, hins]
        have hstep : C (p ++ y :: x :: t) = C ((p ++ [y]) ++ x :: t) := by
          rw [List.append_assoc]
          simp
        rw [hstep, ih ht x (p ++ [y])]
        have hstep2 : C ((p ++ [y]) ++ t.orderedInsert (· ≤ ·) x) =
            C (p ++ y :: t.orderedInsert (· ≤ ·) x) := by
          rw [List.append_assoc]
          simp
        rw [hstep2, smul_smul, ← pow_add]
        congr 2
        by_cases hx : odd x = true <;> by_cases hy2 : odd y = true <;>
          simp [hx, hy2, hlt] <;> omega
  -- The coefficient at a repeated odd coordinate is zero.
  have hDBC0 : ∀ (n : I →₀ ℕ) (e : List I → R),
      (∃ j ∈ n.support, odd j = true ∧ 1 < n j) →
        descendantBulkCoefficient odd n e = 0 := by
    intro n e h
    unfold descendantBulkCoefficient
    dsimp only
    simp only [h, ite_true]
  have hsymcons : ∀ (l₁ : List I) (x y : I) (l₂ : List I),
      (fun w => C (i :: w)) (l₁ ++ x :: y :: l₂) =
        ((-1 : ℚ) ^ (if odd x = true ∧ odd y = true then 1 else 0)) •
          (fun w => C (i :: w)) (l₁ ++ y :: x :: l₂) := by
    intro l₁ x y l₂
    exact hsym (i :: l₁) x y l₂
  by_cases hsqm : ∀ j ∈ m.support, odd j = true → m j ≤ 1
  · by_cases hsqmon : ∀ j ∈ (m + Finsupp.single i (1 : ℕ)).support, odd j = true →
        (m + Finsupp.single i (1 : ℕ)) j ≤ 1
    · -- Main case: both monomials odd-squarefree.
      have hms : (m + Finsupp.single i (1 : ℕ)).toMultiset = i ::ₘ m.toMultiset := by
        rw [Finsupp.toMultiset_add, Finsupp.toMultiset_single]
        simp [add_comm]
      have hOCmon : (m + Finsupp.single i (1 : ℕ)).toMultiset.countP (fun j => odd j = true) =
          m.toMultiset.countP (fun j => odd j = true) +
            (if odd i = true then 1 else 0) := by
        rw [hms, Multiset.countP_cons]
      have hsortmon : (m + Finsupp.single i (1 : ℕ)).toMultiset.sort (· ≤ ·) =
          (m.toMultiset.sort (· ≤ ·)).orderedInsert (· ≤ ·) i := by
        rw [hms]
        exact Multiset.sort_cons_eq_orderedInsert (· ≤ ·) i _
      have hB : C ((m.toMultiset.sort (· ≤ ·)).orderedInsert (· ≤ ·) i) =
          ((-1 : ℚ) ^ (if odd i = true then
            (m.toMultiset.sort (· ≤ ·)).countP (fun y => odd y && decide (y < i))
            else 0)) • C (i :: m.toMultiset.sort (· ≤ ·)) := by
        have hmove_app := hmove (m.toMultiset.sort (· ≤ ·))
          (Multiset.pairwise_sort _ _) i []
        simp only [List.nil_append] at hmove_app
        have hs1 : ((-1 : ℚ) ^ (if odd i = true then
              (m.toMultiset.sort (· ≤ ·)).countP (fun y => odd y && decide (y < i))
              else 0)) *
            ((-1 : ℚ) ^ (if odd i = true then
              (m.toMultiset.sort (· ≤ ·)).countP (fun y => odd y && decide (y < i))
              else 0)) = 1 := by
          rw [← pow_add, show (if odd i = true then
                (m.toMultiset.sort (· ≤ ·)).countP (fun y => odd y && decide (y < i))
                else 0) + (if odd i = true then
                (m.toMultiset.sort (· ≤ ·)).countP (fun y => odd y && decide (y < i))
                else 0) = 2 * (if odd i = true then
                (m.toMultiset.sort (· ≤ ·)).countP (fun y => odd y && decide (y < i))
                else 0) by ring, pow_mul, show ((-1 : ℚ)) ^ 2 = 1 from by decide, one_pow]
        calc C ((m.toMultiset.sort (· ≤ ·)).orderedInsert (· ≤ ·) i) =
              (((-1 : ℚ) ^ (if odd i = true then
                  (m.toMultiset.sort (· ≤ ·)).countP (fun y => odd y && decide (y < i))
                  else 0)) *
                ((-1 : ℚ) ^ (if odd i = true then
                  (m.toMultiset.sort (· ≤ ·)).countP (fun y => odd y && decide (y < i))
                  else 0))) •
                C ((m.toMultiset.sort (· ≤ ·)).orderedInsert (· ≤ ·) i) := by
              rw [hs1, one_smul]
          _ = ((-1 : ℚ) ^ (if odd i = true then
                (m.toMultiset.sort (· ≤ ·)).countP (fun y => odd y && decide (y < i))
                else 0)) •
                (((-1 : ℚ) ^ (if odd i = true then
                  (m.toMultiset.sort (· ≤ ·)).countP (fun y => odd y && decide (y < i))
                  else 0)) •
                  C ((m.toMultiset.sort (· ≤ ·)).orderedInsert (· ≤ ·) i)) :=
              (smul_smul _ _ _).symm
          _ = ((-1 : ℚ) ^ (if odd i = true then
                (m.toMultiset.sort (· ≤ ·)).countP (fun y => odd y && decide (y < i))
                else 0)) • C (i :: m.toMultiset.sort (· ≤ ·)) := by
              rw [← hmove_app]
      have hnotrep : ¬ ∃ q, Odd ((fun k => if odd k then (1 : ℤ) else 0) q) ∧
          1 < m q + Finsupp.single i (1 : ℕ) q := by
        rintro ⟨q, hq1, hq2⟩
        have hoddq : odd q = true := by
          by_contra hq
          have hpar0 : (fun k => if odd k then (1 : ℤ) else 0) q = 0 := by simp [hq]
          rw [hpar0] at hq1
          exact Int.not_odd_iff_even.mpr ⟨0, by ring⟩ hq1
        have hqsupp : q ∈ (m + Finsupp.single i (1 : ℕ)).support := by
          rw [Finsupp.mem_support_iff, Finsupp.add_apply]
          omega
        have hle := hsqmon q hqsupp hoddq
        rw [Finsupp.add_apply] at hle
        omega
      have hfourier : ((fourierLeftBulkCoefficient (fun k => if odd k then (1 : ℤ) else 0)
            i m : ℤ) : ℚ) =
          ((-1 : ℚ) ^ (if Odd (if odd i then (1 : ℤ) else 0) then
              m.sum (fun q n => if q < i ∧ Odd (if odd q then (1 : ℤ) else 0) then n else 0)
            else 0)) * ((m i : ℚ) + 1) := by
        rw [fourierLeftBulkCoefficient_of_not_repeated _ _ _ hnotrep, Int.cast_mul,
          Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_add, Int.cast_natCast,
          Int.cast_one]
      have hsumcount : m.toMultiset.countP (fun y => odd y = true ∧ y < i) =
          m.sum (fun q n => if q < i ∧ odd q = true then n else 0) := by
        rw [Finsupp.toMultiset_apply, ← Multiset.coe_countPAddMonoidHom, map_finsuppSum]
        apply Finsupp.sum_congr
        intro q _
        have hsingle : ∀ (n : ℕ) (q : I),
            Multiset.countP (fun y => odd y = true ∧ y < i) (n • ({q} : Multiset I)) =
              if q < i ∧ odd q = true then n else 0 := by
          intro n q
          induction n with
          | zero => simp
          | succ n ih =>
            have hsing : Multiset.countP (fun y => odd y = true ∧ y < i)
                ({q} : Multiset I) =
                if q < i ∧ odd q = true then 1 else 0 := by
              rw [show ({q} : Multiset I) = q ::ₘ 0 from rfl, Multiset.countP_cons]
              by_cases h1 : odd q = true <;> by_cases h2 : q < i <;>
                simp [h1, h2, Multiset.countP_zero]
            rw [succ_nsmul, Multiset.countP_add, ih, hsing]
            by_cases h1 : odd q = true <;> by_cases h2 : q < i <;> simp [h1, h2] <;> omega
        show Multiset.countPAddMonoidHom (fun y => odd y = true ∧ y < i)
            ((m q) • ({q} : Multiset I)) =
          (if q < i ∧ odd q = true then m q else 0)
        rw [Multiset.coe_countPAddMonoidHom]
        exact hsingle (m q) q
      have hs0 : (if odd i = true then
            (m.toMultiset.sort (· ≤ ·)).countP (fun y => odd y && decide (y < i)) else 0) =
          (if Odd (if odd i then (1 : ℤ) else 0) then
            m.sum (fun q n => if q < i ∧ Odd (if odd q then (1 : ℤ) else 0) then n else 0)
          else 0) := by
        by_cases hi : odd i = true
        · have hpari : Odd (if odd i then (1 : ℤ) else 0) := by simp [hi]
          rw [if_pos hi, if_pos hpari]
          have hperm : List.Perm (m.toMultiset.sort (· ≤ ·)) m.toMultiset.toList := by
            rw [← Multiset.coe_eq_coe, Multiset.sort_eq, Multiset.coe_toList]
          rw [hperm.countP_eq (fun y => odd y && decide (y < i))]
          have hcount2 : m.toMultiset.toList.countP (fun y => odd y && decide (y < i)) =
              m.toMultiset.countP (fun y => odd y = true ∧ y < i) := by
            conv_rhs => rw [← Multiset.coe_toList (s := m.toMultiset)]
            rw [Multiset.coe_countP]
            apply List.countP_congr
            intro a _
            by_cases ha : odd a = true <;> simp [ha]
          rw [hcount2, hsumcount]
          apply Finsupp.sum_congr
          intro q _
          by_cases hq : odd q = true <;> simp [hq, Int.odd_iff]
        · have hpari : ¬ Odd (if odd i then (1 : ℤ) else 0) := by
            have hpar : (if odd i then (1 : ℤ) else 0) = 0 := by simp [hi]
            rw [hpar]
            exact Int.not_odd_iff_even.mpr ⟨0, by ring⟩
          rw [if_neg hi, if_neg hpari]
      have hfactN : ((m + Finsupp.single i (1 : ℕ)).prod fun _ n => n.factorial) =
          (m.prod fun _ n => n.factorial) * (m i + 1) := by
        by_cases hi : i ∈ m.support
        · have hsupp : (m + Finsupp.single i (1 : ℕ)).support = m.support := by
            ext q
            by_cases hq : q = i
            · subst hq
              simp only [Finsupp.mem_support_iff, Finsupp.add_apply,
                Finsupp.single_eq_same]
              constructor
              · intro _
                exact Finsupp.mem_support_iff.mp hi
              · intro _
                omega
            · simp only [Finsupp.mem_support_iff, Finsupp.add_apply,
                Finsupp.single_eq_of_ne hq, add_zero]
          have herase : (∏ q ∈ m.support.erase i,
                ((m + Finsupp.single i (1 : ℕ)) q).factorial) =
              ∏ q ∈ m.support.erase i, (m q).factorial := by
            apply Finset.prod_congr rfl
            intro q hq
            have hqne : q ≠ i := (Finset.mem_erase.mp hq).1
            rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hqne, add_zero]
          have hfact : ((m + Finsupp.single i (1 : ℕ)) i).factorial =
              (m i + 1) * (m i).factorial := by
            rw [Finsupp.add_apply, Finsupp.single_eq_same]
            exact Nat.factorial_succ _
          calc ((m + Finsupp.single i (1 : ℕ)).prod fun _ n => n.factorial)
              = (∏ q ∈ m.support, ((m + Finsupp.single i (1 : ℕ)) q).factorial) := by
                simp only [Finsupp.prod, hsupp]
            _ = ((m + Finsupp.single i (1 : ℕ)) i).factorial *
                (∏ q ∈ m.support.erase i, ((m + Finsupp.single i (1 : ℕ)) q).factorial) :=
              (Finset.mul_prod_erase _ _ hi).symm
            _ = ((m i + 1) * (m i).factorial) *
                (∏ q ∈ m.support.erase i, (m q).factorial) := by
                rw [hfact, herase]
            _ = ((m i).factorial * (∏ q ∈ m.support.erase i, (m q).factorial)) *
                (m i + 1) := by ring
            _ = (m.prod fun _ n => n.factorial) * (m i + 1) := by
                simp only [Finsupp.prod]
                rw [← Finset.mul_prod_erase _ _ hi]
        · have hmi : m i = 0 := Finsupp.notMem_support_iff.mp hi
          have hsupp : (m + Finsupp.single i (1 : ℕ)).support = insert i m.support := by
            ext q
            by_cases hq : q = i
            · rw [hq]
              constructor
              · intro _
                exact Finset.mem_insert_self i _
              · intro _
                rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same]
                omega
            · simp only [Finsupp.mem_support_iff, Finset.mem_insert, Finsupp.add_apply,
                Finsupp.single_eq_of_ne hq, add_zero, hq, false_or]
          have herase : ∀ s : Finset I, i ∉ s →
              (∏ q ∈ s, ((m + Finsupp.single i (1 : ℕ)) q).factorial) =
                ∏ q ∈ s, (m q).factorial := by
            intro s hs
            apply Finset.prod_congr rfl
            intro q hq
            have hqne : q ≠ i := by
              rintro rfl
              exact hs hq
            rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hqne, add_zero]
          calc ((m + Finsupp.single i (1 : ℕ)).prod fun _ n => n.factorial)
              = (∏ q ∈ (m + Finsupp.single i (1 : ℕ)).support,
                  ((m + Finsupp.single i (1 : ℕ)) q).factorial) := by
                simp only [Finsupp.prod]
            _ = ((m + Finsupp.single i (1 : ℕ)) i).factorial *
                (∏ q ∈ m.support, ((m + Finsupp.single i (1 : ℕ)) q).factorial) := by
                rw [hsupp, Finset.prod_insert hi]
            _ = (∏ q ∈ m.support, (m q).factorial) := by
                rw [herase _ hi]
                have hfact1 : ((m + Finsupp.single i (1 : ℕ)) i).factorial = 1 := by
                  rw [Finsupp.add_apply, Finsupp.single_eq_same, hmi]
                  decide
                rw [hfact1, one_mul]
            _ = (m.prod fun _ n => n.factorial) * (m i + 1) := by
                rw [hmi]
                simp only [Finsupp.prod]
                simp
      have hfactmon : ((m + Finsupp.single i (1 : ℕ)).prod fun _ n => (n.factorial : ℚ)) =
          ((m.prod fun _ n => (n.factorial : ℚ))) * ((m i : ℚ) + 1) := by
        calc ((m + Finsupp.single i (1 : ℕ)).prod fun _ n => (n.factorial : ℚ))
            = (((m + Finsupp.single i (1 : ℕ)).prod fun _ n => n.factorial : ℕ) : ℚ) := by
              simp only [Finsupp.prod, Nat.cast_prod]
          _ = (((m.prod fun _ n => n.factorial) * (m i + 1) : ℕ) : ℚ) := by
              rw [hfactN]
          _ = ((m.prod fun _ n => (n.factorial : ℚ))) * ((m i : ℚ) + 1) := by
              simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Finsupp.prod, Nat.cast_prod]
      have hexp : ∀ N : ℕ, (N + 1) * N / 2 = N * (N - 1) / 2 + N := by
        intro N
        cases N with
        | zero => simp
        | succ n =>
          have h : (n + 1 + 1) * (n + 1) = (n + 1) * n + (n + 1) * 2 := by ring
          rw [h, show (n + 1) * 2 = 2 * (n + 1) from mul_comm _ _,
            Nat.add_mul_div_left _ _ (show (0 : ℕ) < 2 by decide)]
          simp
      have hfactne : (m.prod fun _ n => (n.factorial : ℚ)) ≠ 0 := by
        simp only [Finsupp.prod, Finset.prod_ne_zero_iff]
        intro a _
        exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hmi1ne : ((m i : ℚ) + 1) ≠ 0 := by
        have h1 : ((m i : ℚ) + 1) = (((m i + 1 : ℕ)) : ℚ) := by
          rw [Nat.cast_add, Nat.cast_one]
        rw [h1]
        exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      rw [hfourier, descendantBulkCoefficient_eq_sorted odd C hsym _ hsqmon,
        descendantBulkCoefficient_eq_sorted odd (fun w => C (i :: w)) hsymcons m hsqm,
        hsortmon, hB, hs0]
      by_cases hi : odd i = true
      · have hpari : Odd (if odd i then (1 : ℤ) else 0) := by simp [hi]
        rw [if_pos hpari, hOCmon]
        simp only [hi, eq_self_iff_true, ite_true]
        rw [show (m.toMultiset.countP (fun j => odd j = true) + 1) *
              ((m.toMultiset.countP (fun j => odd j = true) + 1) - 1) / 2 =
            m.toMultiset.countP (fun j => odd j = true) *
              (m.toMultiset.countP (fun j => odd j = true) - 1) / 2 +
              m.toMultiset.countP (fun j => odd j = true) from by
          rw [Nat.add_sub_cancel]
          exact hexp _]
        rw [smul_smul, smul_smul, smul_smul, smul_smul, smul_smul, hfactmon]
        set OCm := m.toMultiset.countP (fun j => odd j = true) with hOCm
        set s₀ := m.sum (fun q n =>
          if q < i ∧ Odd (if odd q then (1 : ℤ) else 0) then n else 0) with hs₀def
        set Pm : ℚ := (m.prod fun _ n => (n.factorial : ℚ)) with hPm
        have hsign : ((-1 : ℚ)) ^ s₀ * ((-1 : ℚ)) ^ (OCm * (OCm - 1) / 2 + OCm) *
            ((-1 : ℚ)) ^ s₀ =
            ((-1 : ℚ)) ^ OCm * ((-1 : ℚ)) ^ (OCm * (OCm - 1) / 2) := by
          simp only [← pow_add]
          rw [show s₀ + (OCm * (OCm - 1) / 2 + OCm) + s₀ =
              (OCm + OCm * (OCm - 1) / 2) + 2 * s₀ by ring,
            pow_add, pow_mul, show ((-1 : ℚ)) ^ 2 = 1 from by decide, one_pow, mul_one]
        have hscalar : (((-1 : ℚ) ^ s₀ * ((m i : ℚ) + 1)) * (Pm * ((m i : ℚ) + 1))⁻¹ *
            ((-1 : ℚ) ^ (OCm * (OCm - 1) / 2 + OCm))) * ((-1 : ℚ) ^ s₀) =
            (((-1 : ℚ) ^ OCm * Pm⁻¹)) * ((-1 : ℚ) ^ (OCm * (OCm - 1) / 2)) := by
          calc (((-1 : ℚ) ^ s₀ * ((m i : ℚ) + 1)) * (Pm * ((m i : ℚ) + 1))⁻¹ *
                ((-1 : ℚ) ^ (OCm * (OCm - 1) / 2 + OCm))) * ((-1 : ℚ) ^ s₀)
              = (((m i : ℚ) + 1) * (Pm * ((m i : ℚ) + 1))⁻¹) *
                (((-1 : ℚ) ^ s₀ * ((-1 : ℚ) ^ (OCm * (OCm - 1) / 2 + OCm))) *
                  ((-1 : ℚ) ^ s₀)) := by ring
            _ = (((m i : ℚ) + 1) * (Pm * ((m i : ℚ) + 1))⁻¹) *
                (((-1 : ℚ) ^ OCm) * ((-1 : ℚ) ^ (OCm * (OCm - 1) / 2))) := by
                rw [hsign]
            _ = (((-1 : ℚ) ^ OCm * Pm⁻¹)) * ((-1 : ℚ) ^ (OCm * (OCm - 1) / 2)) := by
                rw [mul_inv_rev, mul_inv_cancel_left₀ hmi1ne]
                ring
        convert congrArg (fun x : ℚ => x • C (i :: m.toMultiset.sort (· ≤ ·))) hscalar
          using 1 <;> ring
      · have hpari : ¬ Odd (if odd i then (1 : ℤ) else 0) := by
          have hpar : (if odd i then (1 : ℤ) else 0) = 0 := by simp [hi]
          rw [hpar]
          exact Int.not_odd_iff_even.mpr ⟨0, by ring⟩
        rw [if_neg hpari, hOCmon]
        simp only [hi, ite_false, add_zero, pow_zero, one_mul, mul_one]
        rw [smul_smul, smul_smul, smul_smul, smul_smul, smul_smul, hfactmon]
        set OCm := m.toMultiset.countP (fun j => odd j = true) with hOCm
        set Pm : ℚ := (m.prod fun _ n => (n.factorial : ℚ)) with hPm
        simp only [Bool.false_eq_true, ite_false, pow_zero, mul_one, one_mul]
        have hscalar : (((m i : ℚ) + 1) * (Pm * ((m i : ℚ) + 1))⁻¹) *
            ((-1 : ℚ) ^ (OCm * (OCm - 1) / 2)) =
            Pm⁻¹ * ((-1 : ℚ) ^ (OCm * (OCm - 1) / 2)) := by
          calc (((m i : ℚ) + 1) * (Pm * ((m i : ℚ) + 1))⁻¹) *
                ((-1 : ℚ) ^ (OCm * (OCm - 1) / 2))
              = ((((m i : ℚ) + 1) * ((m i : ℚ) + 1)⁻¹) * Pm⁻¹) *
                ((-1 : ℚ) ^ (OCm * (OCm - 1) / 2)) := by
                rw [mul_inv_rev]
                ring
            _ = Pm⁻¹ * ((-1 : ℚ) ^ (OCm * (OCm - 1) / 2)) := by
                rw [mul_inv_cancel₀ hmi1ne, one_mul]
        convert congrArg (fun x : ℚ => x • C (i :: m.toMultiset.sort (· ≤ ·))) hscalar
          using 1 <;> ring
    · -- `m` squarefree, `m + e_i` repeats the odd letter `i`: both sides vanish.
      push_neg at hsqmon
      obtain ⟨q, hqsupp, hqodd, hq1⟩ := hsqmon
      have hqi : q = i := by
        by_contra hne
        have hmq : m q = (m + Finsupp.single i (1 : ℕ)) q := by
          rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hne, add_zero]
        have hqsuppm : q ∈ m.support := by
          rw [Finsupp.mem_support_iff, hmq]
          exact Finsupp.mem_support_iff.mp hqsupp
        exact absurd (hsqm q hqsuppm hqodd) (by rw [hmq]; exact not_le.mpr hq1)
      rw [hqi] at hqodd hq1 hqsupp
      have h2i : (m + Finsupp.single i (1 : ℕ)) i = m i + 1 := by
        rw [Finsupp.add_apply, Finsupp.single_eq_same]
      have hmi1 : m i = 1 := by
        have hle : m i ≤ 1 := hsqm i (Finsupp.mem_support_iff.mpr (by omega)) hqodd
        omega
      have hf0 : fourierLeftBulkCoefficient (fun k => if odd k then (1 : ℤ) else 0)
          i m = 0 := by
        apply fourierLeftBulkCoefficient_eq_zero_of_repeated_odd
        refine ⟨i, ?_, ?_⟩
        · simp [hqodd]
        · rw [Finsupp.single_eq_same]; omega
      have hCzero : ∀ (p l₁ : List I), (∀ a ∈ l₁, a ≤ i) → ∀ l₂ : List I,
          C (p ++ i :: (l₁ ++ i :: l₂)) = 0 := by
        intro p l₁
        induction l₁ generalizing p with
        | nil =>
          intro _ l₂
          simp only [List.nil_append]
          have h := hsym p i i l₂
          simp [hqodd] at h
          have h2 : (2 : ℚ) • C (p ++ i :: i :: l₂) = 0 := by
            rw [two_smul]
            conv_lhs =>
              arg 2
              rw [h]
            exact add_neg_cancel _
          calc C (p ++ i :: i :: l₂) =
                (2 : ℚ)⁻¹ • ((2 : ℚ) • C (p ++ i :: i :: l₂)) := by
                rw [smul_smul, inv_mul_cancel₀ (by decide : (2 : ℚ) ≠ 0), one_smul]
            _ = 0 := by rw [h2, smul_zero]
        | cons a t ih =>
          intro hl₁ l₂
          have ht : ∀ b ∈ t, b ≤ i := fun b hb => hl₁ b (List.mem_cons_of_mem a hb)
          have h := hsym p i a (t ++ i :: l₂)
          have hgoal : C (p ++ i :: (a :: t ++ i :: l₂)) =
              C (p ++ i :: a :: (t ++ i :: l₂)) := rfl
          rw [hgoal, h]
          have hpre2 : p ++ a :: i :: (t ++ i :: l₂) =
              (p ++ [a]) ++ i :: (t ++ i :: l₂) := by
            rw [List.append_assoc]; simp
          rw [hpre2, ih (p ++ [a]) ht l₂]
          simp
      have hmemsort : i ∈ m.toMultiset.sort (· ≤ ·) := by
        rw [← Multiset.mem_coe, Multiset.sort_eq, Finsupp.mem_toMultiset,
          Finsupp.mem_support_iff, hmi1]
        exact one_ne_zero
      obtain ⟨l₁, l₂, hl⟩ : ∃ s t, m.toMultiset.sort (· ≤ ·) = s ++ i :: t :=
        List.append_of_mem hmemsort
      have hl₁ : ∀ a ∈ l₁, a ≤ i := by
        have hpw : (m.toMultiset.sort (· ≤ ·)).Pairwise (· ≤ ·) :=
          Multiset.pairwise_sort _ _
        rw [hl, List.pairwise_append] at hpw
        exact fun a ha => hpw.2.2 a ha i (by simp)
      have hC0 : C (i :: m.toMultiset.sort (· ≤ ·)) = 0 := by
        rw [hl]
        have h := hCzero [] l₁ hl₁ l₂
        simpa using h
      rw [hf0, descendantBulkCoefficient_eq_sorted odd (fun w => C (i :: w)) hsymcons
        m hsqm, hC0]
      simp
  · -- `m` repeats an odd coordinate: both sides vanish.
    push_neg at hsqm
    obtain ⟨q, hqsupp, hqodd, hq1⟩ := hsqm
    have hf0 : fourierLeftBulkCoefficient (fun k => if odd k then (1 : ℤ) else 0)
        i m = 0 := by
      apply fourierLeftBulkCoefficient_eq_zero_of_repeated_odd
      refine ⟨q, ?_, ?_⟩
      · simp [hqodd]
      · omega
    rw [hf0, hDBC0 m (fun w => C (i :: w)) ⟨q, hqsupp, hqodd, hq1⟩]
    simp

end HodgeAtoms
