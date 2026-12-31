module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.grouping
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.product.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.api
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

open scoped Classical

namespace HodgeAtoms

/-- The odd exponent sum is additive in the monomial. -/
theorem bulkOddExp_add {J : Type*} [LinearOrder J] (theta : J → ℤ) (m₁ m₂ : J →₀ ℕ) :
    bulkOddExp theta (m₁ + m₂) = bulkOddExp theta m₁ + bulkOddExp theta m₂ := by
  rw [bulkOddExp_def, bulkOddExp_def, bulkOddExp_def,
    Finsupp.sum_add_index' (by intro i; by_cases hc : Odd (theta i) <;> simp [hc])
    (by intro i n₁ n₂; by_cases hc : Odd (theta i) <;> simp [hc])]

/-- The odd exponent sum of a list sum is the sum of the odd exponent sums. -/
theorem bulkOddExp_listSum {J : Type*} [LinearOrder J] (theta : J → ℤ) :
    ∀ l : List (J →₀ ℕ), bulkOddExp theta l.sum = (l.map (bulkOddExp theta)).sum := by
  intro l
  induction l with
  | nil => simp [bulkOddExp_def]
  | cons x xs ih =>
    rw [List.sum_cons, bulkOddExp_add, ih]
    rfl

/-- The weighted theta sum and the odd exponent sum agree in `ZMod 2`. -/
theorem bulkOddExp_cast_zmod2 {J : Type*} (theta : J → ℤ) (m : J →₀ ℕ) :
    (((m.sum fun j n => (n : ℤ) * theta j : ℤ)) : ZMod 2) =
      ((bulkOddExp theta m : ℕ) : ZMod 2) := by
  have htwo : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have hterm : ∀ (j : J) (n : ℕ), (((n : ℤ) * theta j : ℤ) : ZMod 2) =
      ((if Odd (theta j) then n else 0 : ℕ) : ZMod 2) := by
    intro j n
    by_cases hj : Odd (theta j)
    · have hθ : ((theta j : ℤ) : ZMod 2) = 1 := ZMod.intCast_eq_one_iff_odd.mpr hj
      rw [if_pos hj]
      push_cast
      rw [hθ, mul_one]
    · have hθ : ((theta j : ℤ) : ZMod 2) = 0 := by
        rcases htwo ((theta j : ℤ) : ZMod 2) with h0 | h1
        · exact h0
        · exact absurd (ZMod.intCast_eq_one_iff_odd.mp h1) hj
      rw [if_neg hj]
      push_cast
      rw [hθ]
      simp
  rw [bulkOddExp_def]
  simp only [Finsupp.sum]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := hterm j (m j)
  push_cast at h
  exact h

/-- Parity of the sum of the two cross exponents over `ZMod 2`. -/
theorem bulkCrossExp_cast_add {J : Type*} [LinearOrder J] (theta : J → ℤ) (a b : J →₀ ℕ) :
    ((bulkCrossExp theta a b : ℕ) : ZMod 2) + ((bulkCrossExp theta b a : ℕ) : ZMod 2) =
      ((bulkOddExp theta a : ℕ) : ZMod 2) * ((bulkOddExp theta b : ℕ) : ZMod 2) +
        (((a.sum fun j n => if Odd (theta j) then n * (b j) else 0) : ℕ) : ZMod 2) := by
  have hexp : ∀ (u v : J →₀ ℕ), ((bulkCrossExp theta u v : ℕ) : ZMod 2) =
      ∑ j ∈ u.support, ∑ k ∈ v.support,
        (if Odd (theta j) ∧ Odd (theta k) ∧ k < j then ((u j : ℕ) : ZMod 2) * ((v k : ℕ) : ZMod 2)
         else 0) := by
    intro u v
    rw [bulkCrossExp_def]
    simp only [Finsupp.sum]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hc : Odd (theta j) ∧ Odd (theta k) ∧ k < j <;> simp [hc]
  have hoddcast : ∀ u : J →₀ ℕ, ((bulkOddExp theta u : ℕ) : ZMod 2) =
      ∑ j ∈ u.support, (if Odd (theta j) then ((u j : ℕ) : ZMod 2) else 0) := by
    intro u
    rw [bulkOddExp_def]
    simp only [Finsupp.sum]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : Odd (theta j) <;> simp [hj]
  have hdiagcast : (((a.sum fun j n => if Odd (theta j) then n * (b j) else 0) : ℕ) : ZMod 2) =
      ∑ j ∈ a.support, (if Odd (theta j) then ((a j : ℕ) : ZMod 2) * ((b j : ℕ) : ZMod 2)
        else 0) := by
    simp only [Finsupp.sum]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : Odd (theta j) <;> simp [hj]
  have hdiag : ∀ j : J, (if Odd (theta j) then ((a j : ℕ) : ZMod 2) * ((b j : ℕ) : ZMod 2)
        else 0) =
      ∑ k ∈ b.support, (if Odd (theta j) ∧ Odd (theta k) ∧ k = j
        then ((a j : ℕ) : ZMod 2) * ((b k : ℕ) : ZMod 2) else 0) := by
    intro j
    by_cases hjb : j ∈ b.support
    · by_cases hjodd : Odd (theta j)
      · rw [Finset.sum_eq_single_of_mem j hjb
          (fun k _ hkne => if_neg (fun h => hkne h.2.2)), if_pos hjodd,
          if_pos ⟨hjodd, hjodd, rfl⟩]
      · rw [if_neg hjodd]
        exact (Finset.sum_eq_zero fun k _ => if_neg (fun h => hjodd h.1)).symm
    · by_cases hjodd : Odd (theta j)
      · have hbj : b j = 0 := Finsupp.notMem_support_iff.mp hjb
        have hsum0 : (∑ k ∈ b.support, (if Odd (theta j) ∧ Odd (theta k) ∧ k = j
            then ((a j : ℕ) : ZMod 2) * ((b k : ℕ) : ZMod 2) else 0)) = 0 := by
          apply Finset.sum_eq_zero
          intro k hk
          apply if_neg
          intro h
          exact hjb (h.2.2 ▸ hk)
        rw [hsum0, if_pos hjodd, hbj]
        simp
      · rw [if_neg hjodd]
        exact (Finset.sum_eq_zero fun k _ => if_neg (fun h => hjodd h.1)).symm
  have hswap : (∑ j ∈ b.support, ∑ k ∈ a.support,
        (if Odd (theta j) ∧ Odd (theta k) ∧ k < j then ((b j : ℕ) : ZMod 2) * ((a k : ℕ) : ZMod 2)
         else 0)) =
      ∑ j ∈ a.support, ∑ k ∈ b.support,
        (if Odd (theta j) ∧ Odd (theta k) ∧ j < k then ((a j : ℕ) : ZMod 2) * ((b k : ℕ) : ZMod 2)
         else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    by_cases ho1 : Odd (theta j) <;> by_cases ho2 : Odd (theta k) <;> simp [ho1, ho2, mul_comm]
  have htwo0 : ∀ y : ZMod 2, y + y = 0 := by decide
  have hper : ∀ (j k : J),
      (if Odd (theta j) ∧ Odd (theta k) ∧ k < j then ((a j : ℕ) : ZMod 2) * ((b k : ℕ) : ZMod 2)
        else 0) +
      (if Odd (theta j) ∧ Odd (theta k) ∧ j < k then ((a j : ℕ) : ZMod 2) * ((b k : ℕ) : ZMod 2)
        else 0) =
      (if Odd (theta j) ∧ Odd (theta k) then ((a j : ℕ) : ZMod 2) * ((b k : ℕ) : ZMod 2)
        else 0) +
      (if Odd (theta j) ∧ Odd (theta k) ∧ k = j then ((a j : ℕ) : ZMod 2) * ((b k : ℕ) : ZMod 2)
        else 0) := by
    intro j k
    rcases lt_trichotomy k j with h | h | h
    · have h2 : ¬ j < k := not_lt.mpr (le_of_lt h)
      have h3 : k ≠ j := ne_of_lt h
      by_cases ho1 : Odd (theta j) <;> by_cases ho2 : Odd (theta k) <;> simp [ho1, ho2, h, h2, h3]
    · subst h
      by_cases ho1 : Odd (theta k) <;> simp [ho1, htwo0]
    · have h2 : ¬ k < j := not_lt.mpr (le_of_lt h)
      have h3 : j ≠ k := ne_of_lt h
      by_cases ho1 : Odd (theta j) <;> by_cases ho2 : Odd (theta k) <;> simp [ho1, ho2, h, h2, h3, eq_comm]
  rw [hexp a b, hexp b a, hswap, hoddcast a, hoddcast b, Finset.sum_mul_sum, hdiagcast]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  have hdiagj : (if Odd (theta j) then ((a j : ℕ) : ZMod 2) * ((b j : ℕ) : ZMod 2) else 0) =
      ∑ k ∈ b.support, (if Odd (theta j) ∧ Odd (theta k) ∧ k = j
        then ((a j : ℕ) : ZMod 2) * ((b k : ℕ) : ZMod 2) else 0) := hdiag j
  rw [hdiagj, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := hper j k
  by_cases ho1 : Odd (theta j) <;> by_cases ho2 : Odd (theta k) <;> simp [ho1, ho2] at h ⊢ <;> exact h

/-- The derivative sign as a power of `-1`. -/
theorem bulkDerivSign_eq_neg_one_pow {J : Type*} (theta : J → ℤ) (a : J) (m : J →₀ ℕ) :
    ((bulkDerivSign theta a m : ℤ) : ℂ) =
      (-1 : ℂ) ^ (if Odd (theta a) then bulkOddExp theta m else 0) := by
  rw [bulkDerivSign_def]
  by_cases h1 : Odd (theta a) ∧ Odd (m.sum fun j n => (n : ℤ) * theta j)
  · rw [if_pos h1, if_pos h1.1]
    have hodd : Odd (bulkOddExp theta m) := (bulkOddExp_parity theta m).mp h1.2
    obtain ⟨k, hk⟩ := hodd
    rw [hk]
    simp [pow_add, pow_mul]
  · rw [if_neg h1]
    by_cases hA : Odd (theta a)
    · rw [if_pos hA]
      have heven : Even (bulkOddExp theta m) := by
        rw [← Nat.not_odd_iff_even]
        intro hoddb
        exact h1 ⟨hA, (bulkOddExp_parity theta m).mpr hoddb⟩
      obtain ⟨k, hk⟩ := heven
      rw [hk, pow_add, ← mul_pow]
      norm_num
    · rw [if_neg hA]
      simp

/-- Pair cross exponent of a block list: the sum over pairs of blocks in list
order of the cross exponent of their monomials. -/
noncomputable def bulkPairsExp {L J : Type*} [AddCommGroup L] [LinearOrder J]
    (theta : J → ℤ) : List (L × (J →₀ ℕ)) → ℕ
  | [] => 0
  | x :: xs => bulkCrossExp theta x.2 xs.sum.2 + bulkPairsExp theta xs

/-- The pair cross exponent of an append is the sum of the parts plus the
cross exponent of the two sums. -/
theorem bulkPairsExp_append {L J : Type*} [AddCommGroup L] [LinearOrder J]
    (theta : J → ℤ) : ∀ (l₁ l₂ : List (L × (J →₀ ℕ))),
      bulkPairsExp theta (l₁ ++ l₂) =
        bulkPairsExp theta l₁ + bulkPairsExp theta l₂ +
          bulkCrossExp theta l₁.sum.2 l₂.sum.2 := by
  intro l₁ l₂
  induction l₁ with
  | nil =>
    have h0 : bulkCrossExp theta (0 : J →₀ ℕ) l₂.sum.2 = 0 := by
      rw [bulkCrossExp_def]
      simp [Finsupp.sum]
    show bulkPairsExp theta l₂ =
      0 + bulkPairsExp theta l₂ + bulkCrossExp theta (0 : J →₀ ℕ) l₂.sum.2
    rw [h0]
    simp
  | cons x xs ih =>
    have hsum2 : ((xs ++ l₂).sum).2 = xs.sum.2 + l₂.sum.2 := by
      rw [List.sum_append]
      rfl
    show bulkCrossExp theta x.2 (xs ++ l₂).sum.2 + bulkPairsExp theta (xs ++ l₂) =
      (bulkCrossExp theta x.2 xs.sum.2 + bulkPairsExp theta xs) + bulkPairsExp theta l₂ +
        bulkCrossExp theta (x.2 + xs.sum.2) l₂.sum.2
    rw [ih, hsum2, bulkCrossExp_add_right, bulkCrossExp_add_left]
    ring

/-- The Koszul sign of a concatenation of sorted block words is `(-1)` to the
pair cross exponent. -/
theorem bulkKoszulSign_blocks_eq {L J : Type*} [AddCommGroup L] [LinearOrder J]
    (theta : J → ℤ) : ∀ blocks : List (L × (J →₀ ℕ)),
      ((bulkKoszulSign theta ((blocks.flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) :
          ℤ) : ℂ) = (-1 : ℂ) ^ (bulkPairsExp theta blocks) := by
  intro blocks
  induction blocks with
  | nil => simp [bulkPairsExp, bulkKoszulSign_empty]
  | cons x xs ih =>
    have hconcat : ((xs.flatMap fun x => x.2.toMultiset.sort (· ≤ ·)) : Multiset J) =
        (xs.sum.2).toMultiset := by
      have h1 : (xs.flatMap fun x => x.2.toMultiset.sort (· ≤ ·)) =
          ((xs.map Prod.snd).flatMap fun m => m.toMultiset.sort (· ≤ ·)) := by
        rw [List.flatMap_map]
      rw [h1, bulkConcatSort_multiset, bulkListSum_snd]
    have hflat : ((x :: xs).flatMap fun x => x.2.toMultiset.sort (· ≤ ·)) =
        x.2.toMultiset.sort (· ≤ ·) ++
          xs.flatMap (fun x => x.2.toMultiset.sort (· ≤ ·)) := rfl
    rw [hflat, bulkKoszulSign_append_get, bulkKoszulSign_sort_get,
      bulkCrossList_sort_of_multiset theta x.2 xs.sum.2 _ hconcat]
    show _ = (-1 : ℂ) ^ (bulkCrossExp theta x.2 xs.sum.2 + bulkPairsExp theta xs)
    push_cast
    rw [pow_add, ih]
    ring

/-- The product of derivative signs over a block list is `(-1)` to the odd
theta exponent of the sum monomial when the direction is odd. -/
theorem bulkDerivSign_prod_list {L J : Type*} [AddCommGroup L] [LinearOrder J]
    (theta : J → ℤ) (a : J) : ∀ l : List (L × (J →₀ ℕ)),
      (l.map fun y => ((bulkDerivSign theta a y.2 : ℤ) : ℂ)).prod =
        (-1 : ℂ) ^ (if Odd (theta a) then bulkOddExp theta l.sum.2 else 0) := by
  intro l
  by_cases hA : Odd (theta a)
  · induction l with
    | nil => simp [bulkOddExp_def, hA]
    | cons x xs ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [bulkDerivSign_eq_neg_one_pow, ih]
      have hsum2 : (x :: xs).sum.2 = x.2 + xs.sum.2 := rfl
      rw [if_pos hA, if_pos hA, hsum2, bulkOddExp_add, if_pos hA, pow_add]
  · induction l with
    | nil => simp [bulkOddExp_def, hA]
    | cons x xs ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [bulkDerivSign_eq_neg_one_pow, ih]
      simp [hA]

/-- `(-1)^n` in `ℂ` depends only on `n` in `ZMod 2`. -/
theorem bulkNegOnePow_eq_of_cast_eq {m n : ℕ} (h : ((m : ℕ) : ZMod 2) = ((n : ℕ) : ZMod 2)) :
    (-1 : ℂ) ^ m = (-1 : ℂ) ^ n := by
  have hmod : m % 2 = n % 2 := (ZMod.natCast_eq_natCast_iff m n 2).mp h
  have h2 : ∀ a : ℕ, ((-1 : ℂ) ^ a) ^ 2 = 1 := by
    intro a
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hpow : ∀ k : ℕ, (-1 : ℂ) ^ k = (-1 : ℂ) ^ (k % 2) := by
    intro k
    conv_lhs => rw [← Nat.mod_add_div k 2]
    rw [pow_add]
    have h2k : (-1 : ℂ) ^ (2 * (k / 2)) = 1 := by
      rw [pow_mul]
      norm_num
    rw [h2k, mul_one]
  rw [hpow m, hpow n, hmod]

/-- The count of a predicate in a list equals the corresponding finsupp sum
of its multiplicity finsupp. -/
theorem bulkCountP_toFinsupp {N : Type*} [DecidableEq N] :
    ∀ (p : N → Bool) (w : List N),
      w.countP p = (((w : Multiset N).toFinsupp).sum fun ℓ n => if p ℓ then n else 0) := by
  intro p w
  induction w with
  | nil => simp
  | cons t w ih =>
    have hcoe : ((t :: w : List N) : Multiset N) = {t} + (w : Multiset N) := by simp
    rw [hcoe, Multiset.toFinsupp_add]
    have hsingle : (({t} : Multiset N).toFinsupp).sum (fun ℓ n => if p ℓ then n else 0) =
        (if p t then 1 else 0) := by
      rw [Multiset.toFinsupp_singleton,
        Finsupp.sum_single_index (by by_cases hp : p t <;> simp [hp])]
    rw [Finsupp.sum_add_index' (by intro ℓ; by_cases hp : p ℓ <;> simp [hp])
      (by intro ℓ n₁ n₂; by_cases hp : p ℓ <;> simp [hp]), hsingle, ← ih]
    by_cases hp : p t <;> simp [List.countP_cons, hp] <;> omega

/-- The first components of a zip are the take of the first list. -/
theorem bulkZipMapFst_take {α β : Type*} :
    ∀ (l₁ : List α) (l₂ : List β), ((l₁.zip l₂).map Prod.fst) = l₁.take l₂.length := by
  intro l₁ l₂
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp
    | cons b l₂ => simp [List.zip_cons_cons, ih]

/-- The odd exponent sum of a block list sum, cast to `ZMod 2`, is the sum of
the casts of the block odd exponent sums. -/
theorem bulkOddExp_sum_cast {L J : Type*} [AddCommGroup L] [LinearOrder J]
    (theta : J → ℤ) : ∀ l : List (L × (J →₀ ℕ)),
      ((bulkOddExp theta l.sum.2 : ℕ) : ZMod 2) =
        (l.map fun y => ((bulkOddExp theta y.2 : ℕ) : ZMod 2)).sum := by
  intro l
  induction l with
  | nil => simp [bulkOddExp_def]
  | cons x xs ih =>
    show ((bulkOddExp theta (x.2 + xs.sum.2) : ℕ) : ZMod 2) = _
    rw [bulkOddExp_add]
    push_cast
    rw [ih]
    simp only [List.map_cons, List.sum_cons]

/-- `zipIdx` starting one later is the shifted `zipIdx`. -/
theorem bulkZipIdx_succ {α : Type*} : ∀ (l : List α) (n : ℕ),
    l.zipIdx (n + 1) = (l.zipIdx n).map (fun p => (p.1, p.2 + 1)) := by
  intro l n
  induction l generalizing n with
  | nil => rfl
  | cons a l ih =>
    rw [List.zipIdx_cons, List.zipIdx_cons, ih (n + 1)]
    rfl

/-- The first components of `zipIdx` are the original list. -/
theorem bulkZipIdx_map_fst {α : Type*} (l : List α) (n : ℕ) :
    (l.zipIdx n).map Prod.fst = l := by
  induction l generalizing n with
  | nil => rfl
  | cons a l ih =>
    rw [List.zipIdx_cons]
    simp only [List.map_cons]
    rw [ih]

/-- Filtering the indexed cons list by the index predicate and taking first
components either keeps the head (when the predicate holds at `0`) or not,
and in both cases shifts the remaining indices by one. -/
theorem bulkZipIdx_filter_map_fst_cons {α : Type*} (a0 : α) (l : List α) (q : ℕ → Bool) :
    (((a0 :: l).zipIdx 0).filter (fun p => q p.2)).map Prod.fst =
      (if q 0 then a0 :: (((l.zipIdx 0).filter (fun p => q (p.2 + 1))).map Prod.fst)
       else (((l.zipIdx 0).filter (fun p => q (p.2 + 1))).map Prod.fst)) := by
  rw [List.zipIdx_cons]
  by_cases h0 : q 0 = true
  · have hf : ((a0, 0) :: l.zipIdx (0 + 1)).filter (fun p => q p.2) =
        (a0, 0) :: (l.zipIdx (0 + 1)).filter (fun p => q p.2) :=
      List.filter_cons_of_pos h0
    rw [if_pos h0, hf]
    simp only [List.map_cons]
    congr 1
    simp only [bulkZipIdx_succ, List.filter_map, List.map_map, Function.comp_def]
  · have hf : ((a0, 0) :: l.zipIdx (0 + 1)).filter (fun p => q p.2) =
        (l.zipIdx (0 + 1)).filter (fun p => q p.2) :=
      List.filter_cons_of_neg h0
    rw [if_neg h0, hf]
    simp only [bulkZipIdx_succ, List.filter_map, List.map_map, Function.comp_def]

/-- The odd-exponent cast of a multiplicity finsupp is the cast of the
corresponding predicate count. -/
theorem bulkOddExp_toFinsupp_countP {N : Type*} [LinearOrder N] (deg : N → ℕ) (w : List N) :
    (↑(bulkOddExp (fun k => if decide (deg k % 2 = 1) then (1 : ℤ) else 0)
      (Multiset.toFinsupp (↑w : Multiset N))) : ZMod 2) =
      (↑(w.countP (fun t => decide (deg t % 2 = 1))) : ZMod 2) := by
  rw [bulkCountP_toFinsupp, bulkOddExp_def]
  congr 1
  refine Finsupp.sum_congr (f := Multiset.toFinsupp (↑w : Multiset N)) ?_
  intro k _
  by_cases h : decide (deg k % 2 = 1) = true <;> simp_all

/-- The after-exponent cast of a multiplicity finsupp is the cast of the
corresponding predicate count. -/
theorem bulkAfterExp_toFinsupp_countP {N : Type*} [LinearOrder N] (deg : N → ℕ) (ℓ : N) (w : List N) :
    (↑(bulkAfterExp (fun k => if decide (deg k % 2 = 1) then (1 : ℤ) else 0) ℓ
      (Multiset.toFinsupp (↑w : Multiset N))) : ZMod 2) =
      (↑(w.countP (fun t => decide (deg t % 2 = 1) && decide (ℓ < t))) : ZMod 2) := by
  rw [bulkCountP_toFinsupp, bulkAfterExp_def]
  congr 1
  refine Finsupp.sum_congr (f := Multiset.toFinsupp (↑w : Multiset N)) ?_
  intro k _
  by_cases h1 : decide (deg k % 2 = 1) = true <;> by_cases h2 : ℓ < k <;> simp_all

/-- Parity transfer for a filtered indexed block list: the cast odd exponent
of the block sum monomial equals the cast odd exponent of the label
multiplicity finsupp, when block parities match label parities. -/
theorem bulkOddExp_filter_sum_cast {L J N : Type*} [AddCommGroup L] [LinearOrder J] [LinearOrder N]
    (theta : J → ℤ) (deg : N → ℕ) (Λ' : List (L × (J →₀ ℕ))) (W' : List N) (J' : Finset ℕ)
    (hlen' : Λ'.length = W'.length)
    (hParΛ' : ∀ (i : ℕ) (hi : i < Λ'.length),
      ((bulkOddExp theta (Λ'[i]'hi).2 : ℕ) : ZMod 2) =
        (if decide (deg (W'[i]'(hlen' ▸ hi)) % 2 = 1) then 1 else 0)) :
    (↑(bulkOddExp theta ((((Λ'.zipIdx 0).filter (fun p => decide (p.2 ∈ J'))).map Prod.fst).sum.2)) : ZMod 2) =
      (↑(bulkOddExp (fun k => if decide (deg k % 2 = 1) then (1 : ℤ) else 0) (Multiset.toFinsupp (↑(((W'.zipIdx 0).filter (fun p => decide (p.2 ∈ J'))).map Prod.fst) : Multiset N))) : ZMod 2) := by
  have hcountPsm : ∀ (p : N → Bool) (l : List N),
      l.countP p = (l.map fun a => if p a then 1 else 0).sum := by
    intro p l
    induction l with
    | nil => rfl
    | cons a l ih => by_cases hp : p a = true <;> simp [List.countP_cons, hp, ih] <;> omega
  set Fodd : ℕ → ZMod 2 := fun i => if h : i < W'.length then
    (if decide (deg (W'[i]'h) % 2 = 1) then (1 : ZMod 2) else 0) else 0 with hFodd
  calc (↑(bulkOddExp theta ((((Λ'.zipIdx 0).filter (fun p => decide (p.2 ∈ J'))).map Prod.fst).sum.2)) : ZMod 2)
      = ((((Λ'.zipIdx 0).filter (fun p => decide (p.2 ∈ J'))).map Prod.fst).map fun y => (↑(bulkOddExp theta y.2) : ZMod 2)).sum :=
        bulkOddExp_sum_cast theta _
    _ = ((((Λ'.zipIdx 0).filter (fun p => decide (p.2 ∈ J'))).map
          (fun p => Fodd p.2)).sum) := by
        rw [List.map_map]
        congr 1
        refine List.map_congr_left fun p hp => ?_
        obtain ⟨a, i⟩ := p
        obtain ⟨-, hi, ha⟩ := List.mem_zipIdx (List.mem_of_mem_filter hp)
        have hi' : i < Λ'.length := by omega
        rw [ha]
        show ((bulkOddExp theta (Λ'[i]'hi').2 : ℕ) : ZMod 2) = Fodd i
        rw [hFodd]
        simp only []
        rw [dif_pos (hlen' ▸ hi'), show W'[i]'(hlen' ▸ hi') = W'[i]'(hlen' ▸ hi') from rfl]
        exact hParΛ' i hi'
    _ = ((((Λ'.zipIdx 0).filter (fun p => decide (p.2 ∈ J'))).map Prod.snd).map Fodd).sum := by
        simp only [List.map_map, Function.comp_def]
    _ = ((((Λ'.zipIdx 0).map Prod.snd).filter (fun i => decide (i ∈ J'))).map Fodd).sum := by
        simp only [List.filter_map, Function.comp_def]
    _ = (((List.range' 0 Λ'.length).filter (fun i => decide (i ∈ J'))).map Fodd).sum := by
        rw [List.zipIdx_map_snd]
    _ = (((List.range' 0 W'.length).filter (fun i => decide (i ∈ J'))).map Fodd).sum := by
        rw [hlen']
    _ = ((((W'.zipIdx 0).map Prod.snd).filter (fun i => decide (i ∈ J'))).map Fodd).sum := by
        rw [List.zipIdx_map_snd]
    _ = ((((W'.zipIdx 0).filter (fun p => decide (p.2 ∈ J'))).map Prod.snd).map Fodd).sum := by
        simp only [List.filter_map, Function.comp_def]
    _ = ((((W'.zipIdx 0).filter (fun p => decide (p.2 ∈ J'))).map (fun p => Fodd p.2)).sum) := by
        simp only [List.map_map, Function.comp_def]
    _ = (((((W'.zipIdx 0).filter (fun p => decide (p.2 ∈ J'))).map Prod.fst).map
          (fun ℓ => ((if decide (deg ℓ % 2 = 1) then 1 else 0 : ℕ) : ZMod 2))).sum) := by
        rw [List.map_map]
        congr 1
        refine List.map_congr_left fun p hp => ?_
        obtain ⟨a, i⟩ := p
        obtain ⟨-, hi, ha⟩ := List.mem_zipIdx (List.mem_of_mem_filter hp)
        have hi' : i < Λ'.length := by omega
        rw [ha]
        show Fodd i = ((if decide (deg (W'[i]'(hlen' ▸ hi')) % 2 = 1) then 1 else 0 : ℕ) : ZMod 2)
        rw [hFodd]
        simp only []
        rw [dif_pos (hlen' ▸ hi'), show W'[i]'(hlen' ▸ hi') = W'[i]'(hlen' ▸ hi') from rfl]
        by_cases h : decide (deg (W'[i]'(hlen' ▸ hi')) % 2 = 1) = true <;> simp [h]
    _ = (↑(((((W'.zipIdx 0).filter (fun p => decide (p.2 ∈ J'))).map Prod.fst)).countP (fun t => decide (deg t % 2 = 1))) : ZMod 2) := by
        rw [hcountPsm]
        simp only [Nat.cast_list_sum, List.map_map, Function.comp_def]
    _ = (↑(bulkOddExp (fun k => if decide (deg k % 2 = 1) then (1 : ℤ) else 0) (Multiset.toFinsupp (↑(((W'.zipIdx 0).filter (fun p => decide (p.2 ∈ J'))).map Prod.fst) : Multiset N))) : ZMod 2) :=
        (bulkOddExp_toFinsupp_countP deg _).symm

/-- Pair cross exponent of a merge: for a label-sorted block list split by a
position set into two sublists, the pair exponent cast to `ZMod 2` is the sum
of the parts, the cross exponent between the parts, and the primary cross
exponent of the label multisets. -/
theorem bulkPairsExp_merge_cast {L J N : Type*} [AddCommGroup L] [LinearOrder J]
    [LinearOrder N] (theta : J → ℤ) (deg : N → ℕ) :
    ∀ (W : List N) (hW : W.Pairwise (· ≤ ·))
      (hSqW : ∀ ℓ, decide (deg ℓ % 2 = 1) = true → W.count ℓ ≤ 1)
      (Λ : List (L × (J →₀ ℕ))) (hlen : Λ.length = W.length) (Jpos : Finset ℕ)
      (hParΛ : ∀ (i : ℕ) (hi : i < Λ.length),
        ((bulkOddExp theta (Λ[i]'hi).2 : ℕ) : ZMod 2) =
          (if decide (deg (W[i]'(hlen ▸ hi)) % 2 = 1) then 1 else 0))
      (hSqΛ : ∀ j, Odd (theta j) → (Λ.map fun y => y.2 j).sum ≤ 1),
      ((bulkPairsExp theta Λ : ℕ) : ZMod 2) =
        ((bulkPairsExp theta (((Λ.zipIdx 0).filter (fun p => decide (p.2 ∈ Jpos))).map Prod.fst) : ℕ) : ZMod 2) +
        ((bulkPairsExp theta (((Λ.zipIdx 0).filter (fun p => decide (p.2 ∉ Jpos))).map Prod.fst) : ℕ) : ZMod 2) +
        ((bulkCrossExp theta
          (((Λ.zipIdx 0).filter (fun p => decide (p.2 ∈ Jpos))).map Prod.fst).sum.2
          (((Λ.zipIdx 0).filter (fun p => decide (p.2 ∉ Jpos))).map Prod.fst).sum.2 : ℕ) : ZMod 2) +
        ((bulkCrossExp (fun k => if decide (deg k % 2 = 1) then (1 : ℤ) else 0)
          ((((W.zipIdx 0).filter (fun p => decide (p.2 ∈ Jpos))).map Prod.fst : List N) : Multiset N).toFinsupp
          ((((W.zipIdx 0).filter (fun p => decide (p.2 ∉ Jpos))).map Prod.fst : List N) : Multiset N).toFinsupp : ℕ) : ZMod 2) ∧
      ((((W.zipIdx 0).filter (fun p => decide (p.2 ∈ Jpos))).map Prod.fst : List N) : Multiset N).toFinsupp +
        ((((W.zipIdx 0).filter (fun p => decide (p.2 ∉ Jpos))).map Prod.fst : List N) : Multiset N).toFinsupp =
        ((W : Multiset N).toFinsupp) := by
  intro W hW hSqW Λ hlen Jpos hParΛ hSqΛ
  induction Λ generalizing W Jpos with
  | nil =>
    cases W with
    | nil => simp [bulkPairsExp, bulkCrossExp_def]
    | cons ℓ W' => simp at hlen
  | cons x Λ' ih =>
    cases W with
    | nil =>
      simp at hlen
    | cons ℓ W' =>
      have hlen' : Λ'.length = W'.length := by
        simp only [List.length_cons] at hlen
        omega
      have hmin : ∀ k ∈ W', ℓ ≤ k := (List.pairwise_cons.mp hW).1
      have hW' : W'.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hW).2
      have hSqW' : ∀ ℓ', decide (deg ℓ' % 2 = 1) = true → W'.count ℓ' ≤ 1 := by
        intro ℓ' hℓ'
        have hle : W'.count ℓ' ≤ (ℓ :: W').count ℓ' := by
          by_cases h : ℓ' = ℓ <;> simp [List.count_cons, h]
        exact le_trans hle (hSqW ℓ' hℓ')
      set J' : Finset ℕ := (Jpos.filter (1 ≤ ·)).image (· - 1) with hJ'
      have hJ'mem : ∀ n : ℕ, n + 1 ∈ Jpos ↔ n ∈ J' := by
        intro n
        constructor
        · intro h
          exact Finset.mem_image.mpr ⟨n + 1, Finset.mem_filter.mpr ⟨h, by omega⟩, by omega⟩
        · intro h
          obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp h
          obtain ⟨hjJ, hj1⟩ := Finset.mem_filter.mp hj
          have hj2 : j = n + 1 := by omega
          rw [hj2] at hjJ
          exact hjJ
      have hfilterJ' : ∀ (l : List (L × (J →₀ ℕ))),
          ((l.zipIdx 0).filter (fun p => decide (p.2 + 1 ∈ Jpos))).map Prod.fst =
            ((l.zipIdx 0).filter (fun p => decide (p.2 ∈ J'))).map Prod.fst := by
        intro l
        congr 1
        refine List.filter_congr fun p _ => ?_
        simp only [decide_eq_decide]
        exact hJ'mem p.2
      have hfilterJ'W : ∀ (l : List N),
          ((l.zipIdx 0).filter (fun p => decide (p.2 + 1 ∈ Jpos))).map Prod.fst =
            ((l.zipIdx 0).filter (fun p => decide (p.2 ∈ J'))).map Prod.fst := by
        intro l
        congr 1
        refine List.filter_congr fun p _ => ?_
        simp only [decide_eq_decide]
        exact hJ'mem p.2
      have hfilterJ'not : ∀ (l : List (L × (J →₀ ℕ))),
          ((l.zipIdx 0).filter (fun p => decide (p.2 + 1 ∉ Jpos))).map Prod.fst =
            ((l.zipIdx 0).filter (fun p => decide (p.2 ∉ J'))).map Prod.fst := by
        intro l
        congr 1
        refine List.filter_congr fun p _ => ?_
        simp only [decide_eq_decide]
        exact not_congr (hJ'mem p.2)
      have hfilterJ'notW : ∀ (l : List N),
          ((l.zipIdx 0).filter (fun p => decide (p.2 + 1 ∉ Jpos))).map Prod.fst =
            ((l.zipIdx 0).filter (fun p => decide (p.2 ∉ J'))).map Prod.fst := by
        intro l
        congr 1
        refine List.filter_congr fun p _ => ?_
        simp only [decide_eq_decide]
        exact not_congr (hJ'mem p.2)
      have hParΛ' : ∀ (i : ℕ) (hi : i < Λ'.length),
          ((bulkOddExp theta (Λ'[i]'hi).2 : ℕ) : ZMod 2) =
            (if decide (deg (W'[i]'(hlen' ▸ hi)) % 2 = 1) then 1 else 0) := by
        intro i hi
        have h := hParΛ (i + 1) (by simp only [List.length_cons]; omega)
        simpa using h
      have hSqΛ' : ∀ j, Odd (theta j) → (Λ'.map fun y => y.2 j).sum ≤ 1 := by
        intro j hj
        have h := hSqΛ j hj
        calc (Λ'.map fun y => y.2 j).sum ≤ ((x :: Λ').map fun y => y.2 j).sum :=
              Nat.le_add_left _ _
          _ ≤ 1 := h
      have hpart : ∀ (l : List (L × (J →₀ ℕ))) (Jp : Finset ℕ),
          (l.sum).2 = ((((l.zipIdx 0).filter (fun p => decide (p.2 ∈ Jp))).map Prod.fst).sum).2 +
            ((((l.zipIdx 0).filter (fun p => decide (p.2 ∉ Jp))).map Prod.fst).sum).2 := by
        intro l Jp
        have h2 : (l.zipIdx 0).map (fun p => p.1.2) = l.map Prod.snd := by
          show (l.zipIdx 0).map (Prod.snd ∘ Prod.fst) = l.map Prod.snd
          rw [← List.map_map, bulkZipIdx_map_fst]
        have h3 : (l.map Prod.snd).sum =
            ((((l.zipIdx 0).filter (fun p => decide (p.2 ∈ Jp))).map Prod.fst).map Prod.snd).sum +
            ((((l.zipIdx 0).filter (fun p => decide (p.2 ∉ Jp))).map Prod.fst).map Prod.snd).sum := by
          have hperm := List.filter_append_perm (fun p => decide (p.2 ∈ Jp)) (l.zipIdx 0)
          have hfilternot : (l.zipIdx 0).filter (fun p => !decide (p.2 ∈ Jp)) =
              (l.zipIdx 0).filter (fun p => decide (p.2 ∉ Jp)) := by
            refine List.filter_congr fun p _ => ?_
            rw [decide_not]
          have hsum_eq := (hperm.map (fun p => p.1.2)).sum_eq
          rw [List.map_append, List.sum_append, hfilternot] at hsum_eq
          rw [← h2, List.map_map, List.map_map]
          exact hsum_eq.symm
        calc (l.sum).2 = (l.map Prod.snd).sum := (bulkListSum_snd l).symm
          _ = ((((l.zipIdx 0).filter (fun p => decide (p.2 ∈ Jp))).map Prod.fst).map Prod.snd).sum +
              ((((l.zipIdx 0).filter (fun p => decide (p.2 ∉ Jp))).map Prod.fst).map Prod.snd).sum := h3
          _ = ((((l.zipIdx 0).filter (fun p => decide (p.2 ∈ Jp))).map Prod.fst).sum).2 +
              ((((l.zipIdx 0).filter (fun p => decide (p.2 ∉ Jp))).map Prod.fst).sum).2 := by
              rw [bulkListSum_snd, bulkListSum_snd]
      obtain ⟨ih1, ih2⟩ := ih W' hW' hSqW' hlen' J' hParΛ' hSqΛ'
      have hcons : ∀ (y : L × (J →₀ ℕ)) (ys : List (L × (J →₀ ℕ))),
          ((bulkPairsExp theta (y :: ys) : ℕ) : ZMod 2) =
            ((bulkCrossExp theta y.2 ys.sum.2 : ℕ) : ZMod 2) +
              ((bulkPairsExp theta ys : ℕ) : ZMod 2) := by
        intro y ys
        simp only [bulkPairsExp, Nat.cast_add]
      have hP' : (((ℓ :: W' : List N) : Multiset N).toFinsupp) =
          Finsupp.single ℓ 1 + ((W' : Multiset N).toFinsupp) := by
        rw [← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.toFinsupp_add, Multiset.toFinsupp_singleton]
      by_cases h0J : (0 : ℕ) ∈ Jpos
      · have hΛ1 : (((x :: Λ').zipIdx 0).filter (fun p => decide (p.2 ∈ Jpos))).map Prod.fst =
            x :: (((Λ'.zipIdx 0).filter (fun p => decide (p.2 ∈ J'))).map Prod.fst) := by
          rw [bulkZipIdx_filter_map_fst_cons x Λ' (fun n => decide (n ∈ Jpos))]
          rw [if_pos (by simp [h0J]), hfilterJ' Λ']
        have hΛ2 : (((x :: Λ').zipIdx 0).filter (fun p => decide (p.2 ∉ Jpos))).map Prod.fst =
            (((Λ'.zipIdx 0).filter (fun p => decide (p.2 ∉ J'))).map Prod.fst) := by
          rw [bulkZipIdx_filter_map_fst_cons x Λ' (fun n => decide (n ∉ Jpos))]
          rw [if_neg (by simp [h0J]), hfilterJ'not Λ']
        have hW1 : ((((ℓ :: W').zipIdx 0).filter (fun p => decide (p.2 ∈ Jpos))).map Prod.fst : List N) =
            ℓ :: ((((W'.zipIdx 0).filter (fun p => decide (p.2 ∈ J'))).map Prod.fst : List N)) := by
          rw [bulkZipIdx_filter_map_fst_cons ℓ W' (fun n => decide (n ∈ Jpos))]
          rw [if_pos (by simp [h0J]), hfilterJ'W W']
        have hW2 : ((((ℓ :: W').zipIdx 0).filter (fun p => decide (p.2 ∉ Jpos))).map Prod.fst : List N) =
            ((((W'.zipIdx 0).filter (fun p => decide (p.2 ∉ J'))).map Prod.fst : List N)) := by
          rw [bulkZipIdx_filter_map_fst_cons ℓ W' (fun n => decide (n ∉ Jpos))]
          rw [if_neg (by simp [h0J]), hfilterJ'notW W']
        have hP1eq : Multiset.toFinsupp
              (↑((((ℓ :: W').zipIdx 0).filter (fun p => decide (p.2 ∈ Jpos))).map Prod.fst) : Multiset N) =
            Finsupp.single ℓ 1 + Multiset.toFinsupp
              (↑((((W'.zipIdx 0).filter (fun p => decide (p.2 ∈ J'))).map Prod.fst) : Multiset N)) := by
          rw [hW1, ← Multiset.cons_coe, ← Multiset.singleton_add,
            Multiset.toFinsupp_add, Multiset.toFinsupp_singleton]
        have hP2eq : Multiset.toFinsupp
              (↑((((ℓ :: W').zipIdx 0).filter (fun p => decide (p.2 ∉ Jpos))).map Prod.fst) : Multiset N) =
            Multiset.toFinsupp
              (↑((((W'.zipIdx 0).filter (fun p => decide (p.2 ∉ J'))).map Prod.fst) : Multiset N)) := by
          rw [hW2]
        have hsingle0 : ((bulkCrossExp (fun k => if decide (deg k % 2 = 1) then (1 : ℤ) else 0)
            (Finsupp.single ℓ 1)
            ((((W'.zipIdx 0).filter (fun p => decide (p.2 ∉ J'))).map Prod.fst : List N) : Multiset N).toFinsupp : ℕ) : ZMod 2) = 0 := by
          rw [bulkCrossExp_single_left]
          by_cases hoddP : decide (deg ℓ % 2 = 1) = true
          · rw [if_pos (by simp [hoddP] :
              Odd ((fun k => if decide (deg k % 2 = 1) then (1 : ℤ) else 0) ℓ))]
            have hbefore0 : bulkBeforeExp (fun k => if decide (deg k % 2 = 1) then (1 : ℤ) else 0) ℓ
                ((((W'.zipIdx 0).filter (fun p => decide (p.2 ∉ J'))).map Prod.fst : List N) : Multiset N).toFinsupp = 0 := by
              rw [bulkBeforeExp_def]
              simp only [Finsupp.sum]
              refine Finset.sum_eq_zero fun k hk => ?_
              have hkW2' : k ∈ ((((W'.zipIdx 0).filter (fun p => decide (p.2 ∉ J'))).map Prod.fst : List N)) := by
                have hcount : ((((W'.zipIdx 0).filter (fun p => decide (p.2 ∉ J'))).map Prod.fst : List N) : Multiset N).count k ≠ 0 := by
                  have h1 : (((((W'.zipIdx 0).filter (fun p => decide (p.2 ∉ J'))).map Prod.fst : List N) : Multiset N).toFinsupp) k ≠ 0 :=
                    Finsupp.mem_support_iff.mp hk
                  rwa [Multiset.toFinsupp_apply] at h1
                have hmem : k ∈ ((((W'.zipIdx 0).filter (fun p => decide (p.2 ∉ J'))).map Prod.fst : List N) : Multiset N) :=
                  Multiset.count_pos.mp (Nat.pos_of_ne_zero hcount)
                exact Multiset.mem_coe.mp hmem
              have hkW' : k ∈ W' := by
                have hsub : List.Sublist ((((W'.zipIdx 0).filter (fun p => decide (p.2 ∉ J'))).map Prod.fst : List N)) W' := by
                  have h := List.Sublist.map Prod.fst
                    (List.filter_sublist (p := fun p => decide (p.2 ∉ J')) (l := W'.zipIdx 0))
                  rwa [bulkZipIdx_map_fst] at h
                exact hsub.subset hkW2'
              exact if_neg (fun h => (not_lt.mpr (hmin k hkW')) h.1)
            rw [hbefore0]
            simp
          · rw [if_neg (by simp [hoddP] :
              ¬Odd ((fun k => if decide (deg k % 2 = 1) then (1 : ℤ) else 0) ℓ))]
            simp
        constructor
        · rw [hΛ1, hΛ2, hW1, hW2, hcons x Λ', hcons x
            (((Λ'.zipIdx 0).filter (fun p => decide (p.2 ∈ J'))).map Prod.fst), ih1]
          have hpart' := hpart Λ' J'
          have hcrossx : (↑(bulkCrossExp theta x.2 Λ'.sum.2) : ZMod 2) =
              (↑(bulkCrossExp theta x.2 ((((Λ'.zipIdx 0).filter (fun p => decide (p.2 ∈ J'))).map Prod.fst).sum.2)) : ZMod 2) +
              (↑(bulkCrossExp theta x.2 ((((Λ'.zipIdx 0).filter (fun p => decide (p.2 ∉ J'))).map Prod.fst).sum.2)) : ZMod 2) := by
            rw [hpart', bulkCrossExp_add_right]
            exact Nat.cast_add _ _
          have hcrossΛ1 : (↑(bulkCrossExp theta ((x :: (((Λ'.zipIdx 0).filter (fun p => decide (p.2 ∈ J'))).map Prod.fst)).sum.2) ((((Λ'.zipIdx 0).filter (fun p => decide (p.2 ∉ J'))).map Prod.fst).sum.2)) : ZMod 2) =
              (↑(bulkCrossExp theta x.2 ((((Λ'.zipIdx 0).filter (fun p => decide (p.2 ∉ J'))).map Prod.fst).sum.2)) : ZMod 2) +
              (↑(bulkCrossExp theta ((((Λ'.zipIdx 0).filter (fun p => decide (p.2 ∈ J'))).map Prod.fst).sum.2) ((((Λ'.zipIdx 0).filter (fun p => decide (p.2 ∉ J'))).map Prod.fst).sum.2)) : ZMod 2) := by
            show (↑(bulkCrossExp theta (x.2 + ((((Λ'.zipIdx 0).filter (fun p => decide (p.2 ∈ J'))).map Prod.fst).sum.2)) ((((Λ'.zipIdx 0).filter (fun p => decide (p.2 ∉ J'))).map Prod.fst).sum.2)) : ZMod 2) = _
            rw [bulkCrossExp_add_left]
            exact Nat.cast_add _ _
          have hcrossP : (↑(bulkCrossExp (fun k => if decide (deg k % 2 = 1) then (1 : ℤ) else 0) (Multiset.toFinsupp (↑(ℓ :: (((W'.zipIdx 0).filter (fun p => decide (p.2 ∈ J'))).map Prod.fst)) : Multiset N)) (Multiset.toFinsupp (↑(((W'.zipIdx 0).filter (fun p => decide (p.2 ∉ J'))).map Prod.fst) : Multiset N))) : ZMod 2) =
              (↑(bulkCrossExp (fun k => if decide (deg k % 2 = 1) then (1 : ℤ) else 0) (Multiset.toFinsupp (↑(((W'.zipIdx 0).filter (fun p => decide (p.2 ∈ J'))).map Prod.fst) : Multiset N)) (Multiset.toFinsupp (↑(((W'.zipIdx 0).filter (fun p => decide (p.2 ∉ J'))).map Prod.fst) : Multiset N))) : ZMod 2) := by
            have hP1eq : (Multiset.toFinsupp (↑(ℓ :: (((W'.zipIdx 0).filter (fun p => decide (p.2 ∈ J'))).map Prod.fst)) : Multiset N)) =
                Finsupp.single ℓ 1 + (Multiset.toFinsupp (↑(((W'.zipIdx 0).filter (fun p => decide (p.2 ∈ J'))).map Prod.fst) : Multiset N)) := by
              rw [← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.toFinsupp_add, Multiset.toFinsupp_singleton]
            rw [hP1eq, bulkCrossExp_add_left]
            push_cast
            rw [hsingle0, zero_add]
          rw [hcrossx, hcrossΛ1, hcrossP]
          ring
        · have hP1eq : (Multiset.toFinsupp (↑(ℓ :: (((W'.zipIdx 0).filter (fun p => decide (p.2 ∈ J'))).map Prod.fst)) : Multiset N)) =
              Finsupp.single ℓ 1 + (Multiset.toFinsupp (↑(((W'.zipIdx 0).filter (fun p => decide (p.2 ∈ J'))).map Prod.fst) : Multiset N)) := by
            rw [← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.toFinsupp_add, Multiset.toFinsupp_singleton]
          rw [hW1, hW2, hP1eq, add_assoc, ih2]
          exact hP'.symm
      · have hΛ1 : (((x :: Λ').zipIdx 0).filter (fun p => decide (p.2 ∈ Jpos))).map Prod.fst =
            (((Λ'.zipIdx 0).filter (fun p => decide (p.2 ∈ J'))).map Prod.fst) := by
          rw [bulkZipIdx_filter_map_fst_cons x Λ' (fun n => decide (n ∈ Jpos))]
          rw [if_neg (by simp [h0J]), hfilterJ' Λ']
        have hΛ2 : (((x :: Λ').zipIdx 0).filter (fun p => decide (p.2 ∉ Jpos))).map Prod.fst =
            x :: (((Λ'.zipIdx 0).filter (fun p => decide (p.2 ∉ J'))).map Prod.fst) := by
          rw [bulkZipIdx_filter_map_fst_cons x Λ' (fun n => decide (n ∉ Jpos))]
          rw [if_pos (by simp [h0J]), hfilterJ'not Λ']
        have hW1 : ((((ℓ :: W').zipIdx 0).filter (fun p => decide (p.2 ∈ Jpos))).map Prod.fst : List N) =
            ((((W'.zipIdx 0).filter (fun p => decide (p.2 ∈ J'))).map Prod.fst : List N)) := by
          rw [bulkZipIdx_filter_map_fst_cons ℓ W' (fun n => decide (n ∈ Jpos))]
          rw [if_neg (by simp [h0J]), hfilterJ'W W']
        have hW2 : ((((ℓ :: W').zipIdx 0).filter (fun p => decide (p.2 ∉ Jpos))).map Prod.fst : List N) =
            ℓ :: ((((W'.zipIdx 0).filter (fun p => decide (p.2 ∉ J'))).map Prod.fst : List N)) := by
          rw [bulkZipIdx_filter_map_fst_cons ℓ W' (fun n => decide (n ∉ Jpos))]
          rw [if_pos (by simp [h0J]), hfilterJ'notW W']
        have hP2eq : (Multiset.toFinsupp (↑(ℓ :: (((W'.zipIdx 0).filter (fun p => decide (p.2 ∉ J'))).map Prod.fst)) : Multiset N)) =
            Finsupp.single ℓ 1 + (Multiset.toFinsupp (↑(((W'.zipIdx 0).filter (fun p => decide (p.2 ∉ J'))).map Prod.fst) : Multiset N)) := by
          rw [← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.toFinsupp_add, Multiset.toFinsupp_singleton]
        have hdiff : (↑(bulkCrossExp theta x.2 ((((Λ'.zipIdx 0).filter (fun p => decide (p.2 ∈ J'))).map Prod.fst).sum.2)) : ZMod 2) +
            (↑(bulkCrossExp theta ((((Λ'.zipIdx 0).filter (fun p => decide (p.2 ∈ J'))).map Prod.fst).sum.2) x.2) : ZMod 2) +
            (↑(bulkCrossExp (fun k => if decide (deg k % 2 = 1) then (1 : ℤ) else 0) (Multiset.toFinsupp (↑(((W'.zipIdx 0).filter (fun p => decide (p.2 ∈ J'))).map Prod.fst) : Multiset N)) (Finsupp.single ℓ 1)) : ZMod 2) = 0 := by
          have hcast := bulkCrossExp_cast_add theta x.2
            ((((Λ'.zipIdx 0).filter (fun p => decide (p.2 ∈ J'))).map Prod.fst).sum.2)
          have hsum0 : ((x.2.sum fun j n => if Odd (theta j) then
              n * ((((Λ'.zipIdx 0).filter (fun p => decide (p.2 ∈ J'))).map Prod.fst).sum.2 j) else 0 : ℕ) : ZMod 2) = 0 := by
            simp only [Finsupp.sum]
            push_cast
            refine Finset.sum_eq_zero fun j _ => ?_
            by_cases hjodd : Odd (theta j)
            · rw [if_pos hjodd]
              by_cases hx0 : x.2 j = 0
              · simp [hx0]
              · by_cases hsum0' : ((((Λ'.zipIdx 0).filter (fun p => decide (p.2 ∈ J'))).map Prod.fst).sum.2) j = 0
                · simp [hsum0']
                · exfalso
                  have hsubΛ1' : List.Sublist (((Λ'.zipIdx 0).filter (fun p => decide (p.2 ∈ J'))).map Prod.fst) Λ' := by
                    have h := List.Sublist.map Prod.fst
                      (List.filter_sublist (p := fun p => decide (p.2 ∈ J')) (l := Λ'.zipIdx 0))
                    rwa [bulkZipIdx_map_fst] at h
                  obtain ⟨a, haΛ1', hax⟩ : ∃ a ∈ (((Λ'.zipIdx 0).filter (fun p => decide (p.2 ∈ J'))).map Prod.fst), a.2 j ≠ 0 := by
                    by_contra hcon
                    push_neg at hcon
                    apply hsum0'
                    have hsplitgen : ∀ l : List (L × (J →₀ ℕ)),
                        (l.sum.2) j = (l.map fun y => y.2 j).sum := by
                      intro l
                      induction l with
                      | nil => simp
                      | cons y ys ih =>
                        show ((y.2 + ys.sum.2) j) = y.2 j + (ys.map fun y => y.2 j).sum
                        rw [Finsupp.add_apply, ih]
                    have hsplit : ((((Λ'.zipIdx 0).filter (fun p => decide (p.2 ∈ J'))).map Prod.fst).sum.2) j =
                        (((((Λ'.zipIdx 0).filter (fun p => decide (p.2 ∈ J'))).map Prod.fst).map fun y => y.2 j).sum) :=
                      hsplitgen _
                    rw [hsplit]
                    exact List.sum_eq_zero fun y hy => by
                      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
                      exact hcon a ha
                  have hxle : x.2 j ≤ ((x :: Λ').map fun y => y.2 j).sum :=
                    List.single_le_sum (fun y _ => Nat.zero_le _) (x.2 j)
                      (List.mem_map.mpr ⟨x, List.mem_cons_self, rfl⟩)
                  have hale : a.2 j ≤ (Λ'.map fun y => y.2 j).sum :=
                    List.single_le_sum (fun y _ => Nat.zero_le _) (a.2 j)
                      (List.mem_map.mpr ⟨a, hsubΛ1'.subset haΛ1', rfl⟩)
                  have hΛsum : ((x :: Λ').map fun y => y.2 j).sum =
                      x.2 j + (Λ'.map fun y => y.2 j).sum := rfl
                  have h1 := hSqΛ j hjodd
                  omega
            · rw [if_neg hjodd]
          rw [hsum0, add_zero] at hcast
          have hox : ((bulkOddExp theta x.2 : ℕ) : ZMod 2) =
              (if decide (deg ℓ % 2 = 1) then 1 else 0) := by
            have h := hParΛ 0 (by simp)
            simpa using h
          have hcountPsm : ∀ (p : N → Bool) (l : List N),
              l.countP p = (l.map fun a => if p a then 1 else 0).sum := by
            intro p l
            induction l with
            | nil => rfl
            | cons a l ih => by_cases hp : p a = true <;> simp [List.countP_cons, hp, ih] <;> omega
          set Fodd : ℕ → ZMod 2 := fun i => if h : i < W'.length then
            (if decide (deg (W'[i]'h) % 2 = 1) then (1 : ZMod 2) else 0) else 0 with hFodd
          have hoddΛ1 : (↑(bulkOddExp theta ((((Λ'.zipIdx 0).filter (fun p => decide (p.2 ∈ J'))).map Prod.fst).sum.2)) : ZMod 2) =
              (↑(bulkOddExp (fun k => if decide (deg k % 2 = 1) then (1 : ℤ) else 0) (Multiset.toFinsupp (↑(((W'.zipIdx 0).filter (fun p => decide (p.2 ∈ J'))).map Prod.fst) : Multiset N))) : ZMod 2) :=
            bulkOddExp_filter_sum_cast theta deg Λ' W' J' hlen' hParΛ'
          have hafter : (↑(bulkAfterExp (fun k => if decide (deg k % 2 = 1) then (1 : ℤ) else 0) ℓ (Multiset.toFinsupp (↑(((W'.zipIdx 0).filter (fun p => decide (p.2 ∈ J'))).map Prod.fst) : Multiset N))) : ZMod 2) =
              (↑(((((W'.zipIdx 0).filter (fun p => decide (p.2 ∈ J'))).map Prod.fst)).countP (fun t => decide (deg t % 2 = 1) && decide (ℓ < t))) : ZMod 2) :=
            bulkAfterExp_toFinsupp_countP deg ℓ _
          have hsumadd : ∀ (l : List (N × ℕ)) (f g : N × ℕ → ZMod 2),
              (l.map f).sum + (l.map g).sum = (l.map fun x => f x + g x).sum := by
            intro l f g
            induction l with
            | nil => rfl
            | cons a l ih =>
              simp only [List.map_cons, List.sum_cons]
              rw [show (f a + (l.map f).sum) + (g a + (l.map g).sum) =
                  (f a + g a) + ((l.map f).sum + (l.map g).sum) from by ring, ih]
          have hcountsum : (↑((((((W'.zipIdx 0).filter (fun p => decide (p.2 ∈ J'))).map Prod.fst)).countP (fun t => decide (deg t % 2 = 1)) +
                ((((W'.zipIdx 0).filter (fun p => decide (p.2 ∈ J'))).map Prod.fst)).countP (fun t => decide (deg t % 2 = 1) && decide (ℓ < t))) : ℕ) : ZMod 2) =
              (↑(((((W'.zipIdx 0).filter (fun p => decide (p.2 ∈ J'))).map Prod.fst)).countP (fun t => decide (deg t % 2 = 1) && decide (t ≤ ℓ))) : ZMod 2) := by
            rw [Nat.cast_add, hcountPsm, hcountPsm, hcountPsm,
              Nat.cast_list_sum, Nat.cast_list_sum, Nat.cast_list_sum]
            simp only [List.map_map, Function.comp_def]
            rw [hsumadd]
            congr 1
            refine List.map_congr_left fun ⟨t, _i⟩ _ => ?_
            by_cases h1 : decide (deg t % 2 = 1) = true
            · by_cases h2 : ℓ < t
              · have h3 : ¬ t ≤ ℓ := not_le.mpr h2
                simp [h1, h2, h3, show ∀ y : ZMod 2, y + y = 0 from by decide]
              · have h3 : t ≤ ℓ := not_lt.mp h2
                simp [h1, h2, h3]
            · simp [h1]
          by_cases hoddP : decide (deg ℓ % 2 = 1) = true
          · have hoddcount : (↑(bulkOddExp theta ((((Λ'.zipIdx 0).filter (fun p => decide (p.2 ∈ J'))).map Prod.fst).sum.2)) : ZMod 2) +
                (↑(bulkAfterExp (fun k => if decide (deg k % 2 = 1) then (1 : ℤ) else 0) ℓ (Multiset.toFinsupp (↑(((W'.zipIdx 0).filter (fun p => decide (p.2 ∈ J'))).map Prod.fst) : Multiset N))) : ZMod 2) =
              (↑(((((W'.zipIdx 0).filter (fun p => decide (p.2 ∈ J'))).map Prod.fst)).countP (fun t => decide (deg t % 2 = 1) && decide (t ≤ ℓ))) : ZMod 2) := by
              rw [hoddΛ1, hafter, bulkOddExp_toFinsupp_countP, ← Nat.cast_add, hcountsum]
            have hP1'ℓ0 : ((((W'.zipIdx 0).filter (fun p => decide (p.2 ∈ J'))).map Prod.fst : List N).countP
                  (fun t => decide (deg t % 2 = 1) && decide (t ≤ ℓ)) : ZMod 2) = 0 := by
              have hsubW1' : List.Sublist ((((W'.zipIdx 0).filter (fun p => decide (p.2 ∈ J'))).map Prod.fst : List N)) W' := by
                have h := List.Sublist.map Prod.fst
                  (List.filter_sublist (p := fun p => decide (p.2 ∈ J')) (l := W'.zipIdx 0))
                rwa [bulkZipIdx_map_fst] at h
              have hpred : ((((W'.zipIdx 0).filter (fun p => decide (p.2 ∈ J'))).map Prod.fst : List N).countP
                    (fun t => decide (deg t % 2 = 1) && decide (t ≤ ℓ))) =
                  ((((W'.zipIdx 0).filter (fun p => decide (p.2 ∈ J'))).map Prod.fst : List N).countP
                    (fun t => decide (t = ℓ))) := by
                refine List.countP_congr fun t htW1' => ?_
                have htW' : t ∈ W' := hsubW1'.subset htW1'
                have hℓt : ℓ ≤ t := hmin t htW'
                by_cases ht : t = ℓ
                · subst ht
                  simp [hoddP]
                · by_cases ho : decide (deg t % 2 = 1) = true
                  · have hle : ¬ t ≤ ℓ := fun hle => ht (le_antisymm hle hℓt)
                    simp [ho, hle, ht]
                  · simp [ho, ht]
              have hP1'ℓ : ((((W'.zipIdx 0).filter (fun p => decide (p.2 ∈ J'))).map Prod.fst : List N).countP
                    (fun t => decide (t = ℓ))) =
                  (((((W'.zipIdx 0).filter (fun p => decide (p.2 ∈ J'))).map Prod.fst : List N) : Multiset N).toFinsupp) ℓ := by
                rw [bulkCountP_toFinsupp, Finsupp.sum_eq_single ℓ]
                · simp
                · intro k _ hk
                  simp [hk]
                · intro hℓ
                  simp [hℓ]
              have hP1'ℓ0nat : (((((W'.zipIdx 0).filter (fun p => decide (p.2 ∈ J'))).map Prod.fst : List N) : Multiset N).toFinsupp) ℓ = 0 := by
                have hsumℓ : (((((W'.zipIdx 0).filter (fun p => decide (p.2 ∈ J'))).map Prod.fst : List N) : Multiset N).toFinsupp) ℓ +
                    (((((W'.zipIdx 0).filter (fun p => decide (p.2 ∉ J'))).map Prod.fst : List N) : Multiset N).toFinsupp) ℓ =
                    ((W' : Multiset N).toFinsupp) ℓ := by
                  have h := DFunLike.congr_fun ih2 ℓ
                  simpa using h
                have hP''ℓ0 : ((W' : Multiset N).toFinsupp) ℓ = 0 := by
                  rw [Multiset.toFinsupp_apply, Multiset.coe_count]
                  have h := hSqW ℓ hoddP
                  simp [List.count_cons_self] at h
                  omega
                omega
              rw [hpred, hP1'ℓ, hP1'ℓ0nat]
              exact Nat.cast_zero
            rw [hcast, hox, if_pos hoddP, one_mul, bulkCrossExp_single_right,
              if_pos (by simp [hoddP]), hoddcount]
            exact hP1'ℓ0
          · rw [hcast, hox, bulkCrossExp_single_right, if_neg hoddP]
            simp [hoddP]
        constructor
        · rw [hΛ1, hΛ2, hW1, hW2, hcons x Λ', hcons x
            (((Λ'.zipIdx 0).filter (fun p => decide (p.2 ∉ J'))).map Prod.fst), ih1]
          have hpart' := hpart Λ' J'
          have hcrossx : (↑(bulkCrossExp theta x.2 Λ'.sum.2) : ZMod 2) =
              (↑(bulkCrossExp theta x.2 ((((Λ'.zipIdx 0).filter (fun p => decide (p.2 ∈ J'))).map Prod.fst).sum.2)) : ZMod 2) +
              (↑(bulkCrossExp theta x.2 ((((Λ'.zipIdx 0).filter (fun p => decide (p.2 ∉ J'))).map Prod.fst).sum.2)) : ZMod 2) := by
            rw [hpart', bulkCrossExp_add_right]
            exact Nat.cast_add _ _
          have hcrossΛ1 : (↑(bulkCrossExp theta ((((Λ'.zipIdx 0).filter (fun p => decide (p.2 ∈ J'))).map Prod.fst).sum.2) ((x :: (((Λ'.zipIdx 0).filter (fun p => decide (p.2 ∉ J'))).map Prod.fst)).sum.2)) : ZMod 2) =
              (↑(bulkCrossExp theta ((((Λ'.zipIdx 0).filter (fun p => decide (p.2 ∈ J'))).map Prod.fst).sum.2) x.2) : ZMod 2) +
              (↑(bulkCrossExp theta ((((Λ'.zipIdx 0).filter (fun p => decide (p.2 ∈ J'))).map Prod.fst).sum.2) ((((Λ'.zipIdx 0).filter (fun p => decide (p.2 ∉ J'))).map Prod.fst).sum.2)) : ZMod 2) := by
            show (↑(bulkCrossExp theta ((((Λ'.zipIdx 0).filter (fun p => decide (p.2 ∈ J'))).map Prod.fst).sum.2) (x.2 + ((((Λ'.zipIdx 0).filter (fun p => decide (p.2 ∉ J'))).map Prod.fst).sum.2))) : ZMod 2) = _
            rw [bulkCrossExp_add_right]
            exact Nat.cast_add _ _
          have hcrossP : (↑(bulkCrossExp (fun k => if decide (deg k % 2 = 1) then (1 : ℤ) else 0) (Multiset.toFinsupp (↑(((W'.zipIdx 0).filter (fun p => decide (p.2 ∈ J'))).map Prod.fst) : Multiset N)) (Multiset.toFinsupp (↑(ℓ :: (((W'.zipIdx 0).filter (fun p => decide (p.2 ∉ J'))).map Prod.fst)) : Multiset N))) : ZMod 2) =
              (↑(bulkCrossExp (fun k => if decide (deg k % 2 = 1) then (1 : ℤ) else 0) (Multiset.toFinsupp (↑(((W'.zipIdx 0).filter (fun p => decide (p.2 ∈ J'))).map Prod.fst) : Multiset N)) (Finsupp.single ℓ 1)) : ZMod 2) +
              (↑(bulkCrossExp (fun k => if decide (deg k % 2 = 1) then (1 : ℤ) else 0) (Multiset.toFinsupp (↑(((W'.zipIdx 0).filter (fun p => decide (p.2 ∈ J'))).map Prod.fst) : Multiset N)) (Multiset.toFinsupp (↑(((W'.zipIdx 0).filter (fun p => decide (p.2 ∉ J'))).map Prod.fst) : Multiset N))) : ZMod 2) := by
            rw [hP2eq, bulkCrossExp_add_right]
            exact Nat.cast_add _ _
          rw [hcrossx, hcrossΛ1, hcrossP]
          have htwo : ∀ y : ZMod 2, y + y = 0 := by decide
          linear_combination hdiff - htwo (↑(bulkCrossExp theta ((((Λ'.zipIdx 0).filter (fun p => decide (p.2 ∈ J'))).map Prod.fst).sum.2) x.2)) -
            htwo (↑(bulkCrossExp (fun k => if decide (deg k % 2 = 1) then (1 : ℤ) else 0) (Multiset.toFinsupp (↑(((W'.zipIdx 0).filter (fun p => decide (p.2 ∈ J'))).map Prod.fst) : Multiset N)) (Finsupp.single ℓ 1)))
        · rw [hW1, hW2, hP2eq]
          calc ((((W'.zipIdx 0).filter (fun p => decide (p.2 ∈ J'))).map Prod.fst : List N) : Multiset N).toFinsupp +
                (Finsupp.single ℓ 1 + ((((W'.zipIdx 0).filter (fun p => decide (p.2 ∉ J'))).map Prod.fst : List N) : Multiset N).toFinsupp)
              = Finsupp.single ℓ 1 + (((((W'.zipIdx 0).filter (fun p => decide (p.2 ∈ J'))).map Prod.fst : List N) : Multiset N).toFinsupp +
                ((((W'.zipIdx 0).filter (fun p => decide (p.2 ∉ J'))).map Prod.fst : List N) : Multiset N).toFinsupp) := by
                rw [← add_assoc, add_comm ((Multiset.toFinsupp (↑(((W'.zipIdx 0).filter (fun p => decide (p.2 ∈ J'))).map Prod.fst) : Multiset N))) (Finsupp.single ℓ 1), add_assoc]
            _ = Finsupp.single ℓ 1 + ((W' : Multiset N).toFinsupp) := by rw [ih2]
            _ = (((ℓ :: W' : List N) : Multiset N).toFinsupp) := hP'.symm

end HodgeAtoms
