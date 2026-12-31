module

public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul
public import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.product
import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient.api
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

public noncomputable section

open scoped Classical

namespace HodgeAtoms

section

variable {I R : Type*} [LinearOrder I] [Ring R] [Algebra ℂ R] (θ : I → ℤ) (x : I → R)

/-- The product of a family of ring elements over the letters of a monomial in increasing order. -/
def superMonomial (P : I →₀ ℕ) : R := ((P.toMultiset.sort (· ≤ ·)).map x).prod

/-- The sign of moving a letter past another letter. -/
def superSwapSign (i j : I) : ℂ := if Odd (θ i) ∧ Odd (θ j) then -1 else 1

theorem superSwapSign_def (i j : I) :
    superSwapSign θ i j = if Odd (θ i) ∧ Odd (θ j) then -1 else 1 := by
  rfl

theorem superMonomial_def (P : I →₀ ℕ) :
    superMonomial x P = ((P.toMultiset.sort (· ≤ ·)).map x).prod := by
  rfl

theorem superMonomial_zero : superMonomial x 0 = 1 := by
  simp [superMonomial]

/-- A monomial with a least letter split off. -/
theorem superMonomial_add_single_of_le (P : I →₀ ℕ) (i : I) (h : ∀ j, P j ≠ 0 → i ≤ j) :
    superMonomial x (P + Finsupp.single i 1) = x i * superMonomial x P := by
  unfold superMonomial
  have h1 : (P + Finsupp.single i 1).toMultiset = i ::ₘ P.toMultiset := by
    rw [map_add, Finsupp.toMultiset_single, one_smul, add_comm, Multiset.singleton_add]
  rw [h1, Multiset.sort_cons, List.map_cons, List.prod_cons]
  intro b hb
  refine h b ?_
  rw [Finsupp.mem_toMultiset] at hb
  exact Finsupp.mem_support_iff.mp hb

/-- Induction on monomials by adding a letter which is at most all letters present. -/
theorem superMonomial_induction {p : (I →₀ ℕ) → Prop} (h0 : p 0)
    (h1 : ∀ (P : I →₀ ℕ) (i : I), (∀ j, P j ≠ 0 → i ≤ j) → p P → p (P + Finsupp.single i 1))
    (P : I →₀ ℕ) : p P := by
  have key : ∀ (w : List I), w.Pairwise (· ≤ ·) → p (Multiset.toFinsupp (w : Multiset I)) := by
    intro w
    induction w with
    | nil => intro _; simpa using h0
    | cons i w ih =>
      intro hw
      obtain ⟨hi, hw'⟩ := List.pairwise_cons.mp hw
      have h2 : Multiset.toFinsupp ((i :: w : List I) : Multiset I) =
          Multiset.toFinsupp (w : Multiset I) + Finsupp.single i 1 := by
        rw [← Multiset.cons_coe, ← Multiset.singleton_add, map_add, Multiset.toFinsupp_singleton,
          add_comm]
      rw [h2]
      refine h1 _ i (fun j hj => hi j ?_) (ih hw')
      rw [Multiset.toFinsupp_apply] at hj
      exact Multiset.mem_coe.mp (Multiset.count_ne_zero.mp hj)
  have h := key (P.toMultiset.sort (· ≤ ·)) (Multiset.pairwise_sort _ _)
  rwa [Multiset.sort_eq, Finsupp.toMultiset_toFinsupp] at h

/-- The number of odd letters before `i` vanishes if `i` is a least letter. -/
theorem bulkBeforeExp_eq_zero_of_le (P : I →₀ ℕ) (i : I) (h : ∀ j, P j ≠ 0 → i ≤ j) :
    bulkBeforeExp θ i P = 0 := by
  rw [bulkBeforeExp_def]
  refine Finset.sum_eq_zero fun j hj => if_neg fun hc => ?_
  exact absurd (h j (Finsupp.mem_support_iff.mp hj)) (not_le.mpr hc.1)

theorem bulkBeforeExp_single_one (i j : I) :
    bulkBeforeExp θ i (Finsupp.single j 1) = if j < i ∧ Odd (θ j) then 1 else 0 := by
  rw [bulkBeforeExp_def, Finsupp.sum_single_index (by split_ifs <;> rfl)]

variable (hx : ∀ i j, x i * x j = superSwapSign θ i j • (x j * x i))

include hx in
/-- Moving a letter into a monomial costs the sign of the odd letters before it. -/
theorem mul_superMonomial (P : I →₀ ℕ) (i : I) :
    x i * superMonomial x P = ((-1 : ℂ) ^ (if Odd (θ i) then bulkBeforeExp θ i P else 0)) •
      superMonomial x (P + Finsupp.single i 1) := by
  induction P using superMonomial_induction with
  | h0 =>
    rw [bulkBeforeExp_eq_zero_of_le θ 0 i (fun j hj => absurd rfl hj), ite_self, pow_zero,
      one_smul, superMonomial_add_single_of_le x 0 i (fun j hj => absurd rfl hj)]
  | h1 P k hk ih =>
    rcases le_or_gt i k with hik | hki
    · have hall : ∀ j, (P + Finsupp.single k 1 : I →₀ ℕ) j ≠ 0 → i ≤ j := by
        intro j hj
        by_cases hjk : j = k
        · exact hjk ▸ hik
        · refine hik.trans (hk j ?_)
          rwa [Finsupp.add_apply, Finsupp.single_eq_of_ne hjk, add_zero] at hj
      rw [bulkBeforeExp_eq_zero_of_le θ _ i hall, ite_self, pow_zero, one_smul,
        superMonomial_add_single_of_le x _ i hall]
    · have hswap : ∀ j, (P + Finsupp.single i 1 : I →₀ ℕ) j ≠ 0 → k ≤ j := by
        intro j hj
        by_cases hji : j = i
        · exact hji ▸ hki.le
        · refine hk j ?_
          rwa [Finsupp.add_apply, Finsupp.single_eq_of_ne hji, add_zero] at hj
      rw [superMonomial_add_single_of_le x P k hk, ← mul_assoc, hx i k, smul_mul_assoc, mul_assoc,
        ih, mul_smul_comm, smul_smul, ← superMonomial_add_single_of_le x _ k hswap,
        add_right_comm P (Finsupp.single i 1) (Finsupp.single k 1), bulkBeforeExp_add,
        bulkBeforeExp_single_one]
      congr 1
      unfold superSwapSign
      by_cases hi : Odd (θ i) <;> by_cases hk' : Odd (θ k) <;> simp [hi, hk', hki, pow_succ]

include hx in
/-- The product of two monomials is the monomial of the sum, up to the Koszul sign. -/
theorem superMonomial_mul (P Q : I →₀ ℕ) :
    superMonomial x P * superMonomial x Q =
      ((-1 : ℂ) ^ bulkCrossExp θ P Q) • superMonomial x (P + Q) := by
  induction P using superMonomial_induction with
  | h0 =>
    rw [superMonomial_zero, one_mul, zero_add, bulkCrossExp_def, Finsupp.sum_zero_index, pow_zero,
      one_smul]
  | h1 P k hk ih =>
    rw [superMonomial_add_single_of_le x P k hk, mul_assoc, ih, mul_smul_comm,
      mul_superMonomial θ x hx, smul_smul, bulkCrossExp_add_left, bulkCrossExp_single_left,
      bulkBeforeExp_add, bulkBeforeExp_eq_zero_of_le θ P k hk, zero_add, ← pow_add,
      add_right_comm P Q]

include hx in
/-- A monomial with a repeated odd letter vanishes. -/
theorem superMonomial_eq_zero (P : I →₀ ℕ) (i : I) (hi : Odd (θ i)) (hP : 1 < P i) :
    superMonomial x P = 0 := by
  have h1 : x i * x i = 0 := by
    have h := hx i i
    rw [superSwapSign, if_pos ⟨hi, hi⟩, neg_smul, one_smul] at h
    have h2 : (2 : ℂ) • (x i * x i) = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp h
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have h3 : superMonomial x (Finsupp.single i 1) = x i := by
    have h := superMonomial_add_single_of_le x 0 i fun j hj => absurd rfl hj
    rwa [zero_add, superMonomial_zero, mul_one] at h
  have hs : ∀ (n : ℕ) (r : R), ((-1 : ℂ) ^ n) • r = 0 → r = 0 := fun n r h =>
    (smul_eq_zero.mp h).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  have h4 : superMonomial x (Finsupp.single i 1 + Finsupp.single i 1) = 0 :=
    hs _ _ (by rw [← superMonomial_mul θ x hx, h3, h1])
  have h5 : Finsupp.single i 1 + Finsupp.single i 1 +
      (P - (Finsupp.single i 1 + Finsupp.single i 1)) = P := by
    refine add_tsub_cancel_of_le ?_
    rw [← Finsupp.single_add]
    exact Finsupp.single_le_iff.mpr hP
  rw [← h5]
  exact hs _ _ (by rw [← superMonomial_mul θ x hx, h4, zero_mul])

variable (θa : ℤ) (y : I → R)

/-- The derivative of a word by the signed Leibniz rule, with prescribed derivatives `y` of the
letters. -/
def superWordDeriv : List I → R
  | [] => 0
  | i :: w => y i * (w.map x).prod +
      ((if Odd θa ∧ Odd (θ i) then (-1 : ℂ) else 1) • x i) * superWordDeriv w

theorem superWordDeriv_nil : superWordDeriv θ x θa y [] = 0 := by
  rfl

theorem superWordDeriv_cons (i : I) (w : List I) :
    superWordDeriv θ x θa y (i :: w) = y i * (w.map x).prod +
      ((if Odd θa ∧ Odd (θ i) then (-1 : ℂ) else 1) • x i) * superWordDeriv θ x θa y w := by
  rfl

/-- The signed derivative of a monomial. -/
def superMonomialDeriv (P : I →₀ ℕ) : R :=
  superWordDeriv θ x θa y (P.toMultiset.sort (· ≤ ·))

theorem superMonomialDeriv_def (P : I →₀ ℕ) :
    superMonomialDeriv θ x θa y P = superWordDeriv θ x θa y (P.toMultiset.sort (· ≤ ·)) := by
  rfl

theorem superMonomialDeriv_zero : superMonomialDeriv θ x θa y 0 = 0 := by
  simp [superMonomialDeriv, superWordDeriv]

theorem superMonomialDeriv_add_single_of_le (P : I →₀ ℕ) (i : I) (h : ∀ j, P j ≠ 0 → i ≤ j) :
    superMonomialDeriv θ x θa y (P + Finsupp.single i 1) = y i * superMonomial x P +
      ((if Odd θa ∧ Odd (θ i) then (-1 : ℂ) else 1) • x i) * superMonomialDeriv θ x θa y P := by
  unfold superMonomialDeriv superMonomial
  have h1 : (P + Finsupp.single i 1).toMultiset = i ::ₘ P.toMultiset := by
    rw [map_add, Finsupp.toMultiset_single, one_smul, add_comm, Multiset.singleton_add]
  rw [h1, Multiset.sort_cons]
  · rfl
  intro b hb
  refine h b ?_
  rw [Finsupp.mem_toMultiset] at hb
  exact Finsupp.mem_support_iff.mp hb

/-- The coefficient of a letter in the signed derivative of a monomial. -/
def superDerivCoeff (P : I →₀ ℕ) (j : I) : ℂ :=
  if P j = 0 then 0 else
    (-1 : ℂ) ^ (if Odd (θ j) then bulkBeforeExp θ j P else 0) * (P j : ℂ)

theorem superDerivCoeff_eq_zero (P : I →₀ ℕ) (j : I) (h : P j = 0) : superDerivCoeff θ P j = 0 :=
  if_pos h

theorem superDerivCoeff_add_single (P : I →₀ ℕ) (j : I)
    (hP : ∀ i, Odd (θ i) → (P + Finsupp.single j 1 : I →₀ ℕ) i ≤ 1) :
    superDerivCoeff θ (P + Finsupp.single j 1 : I →₀ ℕ) j = (fourierLeftBulkCoefficient θ j P : ℂ) := by
  have hne : ¬ ∃ i, Odd (θ i) ∧ 1 < P i + Finsupp.single j 1 i := by
    rintro ⟨i, hi, hlt⟩
    exact absurd (hP i hi) (not_le.mpr hlt)
  have hval : (P + Finsupp.single j 1 : I →₀ ℕ) j = P j + 1 := by
    rw [Finsupp.add_apply, Finsupp.single_eq_same]
  rw [superDerivCoeff, hval, if_neg (Nat.succ_ne_zero _), fourierLeftBulkCoefficient_def,
    if_neg hne, bulkBeforeExp_add, bulkBeforeExp_single, add_zero, bulkBeforeExp_def]
  push_cast
  rfl

variable [Fintype I]
  (hxy : ∀ i j, x i * y j = (if Odd (θ i) ∧ Odd (θa + θ j) then (-1 : ℂ) else 1) • (y j * x i))

include hx hxy in
/-- The signed derivative of a monomial without repeated odd letters: the derivative of each
letter moves to the front, and the rest is the monomial with this letter removed. -/
theorem superMonomialDeriv_eq (P : I →₀ ℕ) (hP : ∀ i, Odd (θ i) → P i ≤ 1) :
    superMonomialDeriv θ x θa y P =
      ∑ j, superDerivCoeff θ P j • (y j * superMonomial x (P - Finsupp.single j 1)) := by
  induction P using superMonomial_induction with
  | h0 =>
    rw [superMonomialDeriv_zero]
    exact (Finset.sum_eq_zero fun j _ => by
      rw [superDerivCoeff, if_pos (Finsupp.zero_apply), zero_smul]).symm
  | h1 P i hi ih =>
    have hP' : ∀ k, Odd (θ k) → P k ≤ 1 := fun k hk =>
      le_trans (by rw [Finsupp.add_apply]; exact Nat.le_add_right _ _) (hP k hk)
    rw [superMonomialDeriv_add_single_of_le θ x θa y P i hi, ih hP', Finset.mul_sum]
    have hfirst : y i * superMonomial x P = ∑ j, (if j = i then (1 : ℂ) else 0) •
        (y j * superMonomial x (P + Finsupp.single i 1 - Finsupp.single j 1)) := by
      rw [Finset.sum_eq_single i]
      · rw [if_pos rfl, one_smul, add_tsub_cancel_right]
      · intro j _ hj
        rw [if_neg hj, zero_smul]
      · exact fun h => absurd (Finset.mem_univ i) h
    rw [hfirst, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hPj : P j = 0
    · have h0 : superDerivCoeff θ P j = 0 := by rw [superDerivCoeff, if_pos hPj]
      rw [h0, zero_smul, mul_zero, add_zero]
      congr 1
      by_cases hji : j = i
      · subst hji
        have hv : (P + Finsupp.single j 1 : I →₀ ℕ) j = 1 := by
          rw [Finsupp.add_apply, Finsupp.single_eq_same, hPj]
        rw [if_pos rfl, superDerivCoeff, hv, if_neg one_ne_zero, bulkBeforeExp_add,
          bulkBeforeExp_eq_zero_of_le θ P j hi, bulkBeforeExp_single, add_zero, ite_self, pow_zero,
          Nat.cast_one, mul_one]
      · have hv : (P + Finsupp.single i 1 : I →₀ ℕ) j = 0 := by
          rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hji, hPj, add_zero]
        rw [if_neg hji, superDerivCoeff, if_pos hv]
    · have hij : i ≤ j := hi j hPj
      have hsub : P + Finsupp.single i 1 - Finsupp.single j 1 =
          P - Finsupp.single j 1 + Finsupp.single i 1 := by
        refine (tsub_add_eq_add_tsub ?_).symm
        exact Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hPj)
      have hmin : ∀ k, (P - Finsupp.single j 1 : I →₀ ℕ) k ≠ 0 → i ≤ k := by
        intro k hk
        refine hi k fun h0 => hk ?_
        rw [Finsupp.tsub_apply, h0, zero_tsub]
      have hterm : ((if Odd θa ∧ Odd (θ i) then (-1 : ℂ) else 1) • x i) *
            (superDerivCoeff θ P j • (y j * superMonomial x (P - Finsupp.single j 1))) =
          (superSwapSign θ i j * superDerivCoeff θ P j) •
            (y j * superMonomial x (P + Finsupp.single i 1 - Finsupp.single j 1)) := by
        rw [hsub, superMonomial_add_single_of_le x _ i hmin, smul_mul_assoc, mul_smul_comm,
          ← mul_assoc, hxy i j, smul_mul_assoc, mul_assoc, smul_smul, smul_smul]
        congr 1
        unfold superSwapSign
        by_cases h1 : Odd θa <;> by_cases h2 : Odd (θ i) <;> by_cases h3 : Odd (θ j) <;>
          simp [h1, h2, h3, Int.odd_add, ← Int.not_odd_iff_even]
      rw [hterm, ← add_smul]
      congr 1
      by_cases hji : j = i
      · subst hji
        have heven : ¬ Odd (θ j) := fun ho => by
          have := hP j ho
          rw [Finsupp.add_apply, Finsupp.single_eq_same] at this
          omega
        have hv : (P + Finsupp.single j 1 : I →₀ ℕ) j = P j + 1 := by
          rw [Finsupp.add_apply, Finsupp.single_eq_same]
        rw [if_pos rfl, superDerivCoeff, superDerivCoeff, hv, if_neg hPj,
          if_neg (Nat.succ_ne_zero _), if_neg heven, if_neg heven, superSwapSign,
          if_neg (fun h => heven h.1)]
        push_cast
        ring
      · have hlt : i < j := lt_of_le_of_ne hij (Ne.symm hji)
        have hv : (P + Finsupp.single i 1 : I →₀ ℕ) j = P j := by
          rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hji, add_zero]
        rw [if_neg hji, zero_add, superDerivCoeff, superDerivCoeff, hv, if_neg hPj, if_neg hPj,
          bulkBeforeExp_add, bulkBeforeExp_single_one, superSwapSign]
        by_cases h2 : Odd (θ i) <;> by_cases h3 : Odd (θ j) <;>
          simp [h2, h3, hlt, pow_succ]

end

end HodgeAtoms
