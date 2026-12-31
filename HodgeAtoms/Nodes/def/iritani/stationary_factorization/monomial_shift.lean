module

public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.super_monomials
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

public noncomputable section

open scoped Classical

namespace HodgeAtoms

section

variable {I R : Type*} [LinearOrder I] [Ring R] [Algebra ℂ R]

/-- A letter which commutes with all letters may be collected on the left of a monomial. -/
theorem superMonomial_eq_pow_mul_erase (x : I → R) (i₀ : I) (hx : ∀ i, x i * x i₀ = x i₀ * x i)
    (P : I →₀ ℕ) : superMonomial x P = x i₀ ^ P i₀ * superMonomial x (P.erase i₀) := by
  refine superMonomial_induction
    (p := fun P => superMonomial x P = x i₀ ^ P i₀ * superMonomial x (P.erase i₀)) ?_ ?_ P
  · rw [Finsupp.erase_zero, Finsupp.zero_apply, pow_zero, one_mul]
  · intro P i hi ih
    rw [superMonomial_add_single_of_le x P i hi, ih]
    by_cases h : i = i₀
    · subst h
      rw [Finsupp.erase_add, Finsupp.erase_single, add_zero, Finsupp.add_apply,
        Finsupp.single_eq_same, pow_succ', mul_assoc]
    · have h1 : (P + Finsupp.single i 1).erase i₀ = P.erase i₀ + Finsupp.single i 1 := by
        rw [Finsupp.erase_add, Finsupp.erase_single_ne (Ne.symm h)]
      have h2 : ∀ j, (P.erase i₀) j ≠ 0 → i ≤ j := fun j hj => hi j fun h0 => hj (by
        by_cases hj' : j = i₀
        · rw [hj', Finsupp.erase_same]
        · rw [Finsupp.erase_ne hj', h0])
      have h3 : (P + Finsupp.single i 1 : I →₀ ℕ) i₀ = P i₀ := by
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm h), add_zero]
      rw [h1, superMonomial_add_single_of_le x _ i h2, h3, ← mul_assoc, ← mul_assoc]
      congr 1
      exact (show Commute (x i) (x i₀) from hx i).pow_right _

/-- Monomials agree when the letters which occur agree. -/
theorem superMonomial_congr (x y : I → R) (P : I →₀ ℕ) (h : ∀ i, P i ≠ 0 → x i = y i) :
    superMonomial x P = superMonomial y P := by
  rw [superMonomial_def, superMonomial_def]
  congr 1
  refine List.map_congr_left fun i hi => h i ?_
  rw [Multiset.mem_sort, Finsupp.mem_toMultiset] at hi
  exact Finsupp.mem_support_iff.mp hi

/-- The binomial formula for a monomial in which one central letter is shifted by a central
element. -/
theorem superMonomial_update_add (x : I → R) (i₀ : I) (η : R)
    (hx : ∀ i, x i * x i₀ = x i₀ * x i) (hη : ∀ r, r * η = η * r) (P : I →₀ ℕ) :
    superMonomial (Function.update x i₀ (x i₀ + η)) P =
      ∑ m ∈ Finset.range (P i₀ + 1),
        ((P i₀).choose m : R) * (superMonomial x (P - Finsupp.single i₀ m) * η ^ m) := by
  let y := Function.update x i₀ (x i₀ + η)
  have hy0 : y i₀ = x i₀ + η := Function.update_self _ _ _
  have hy : ∀ i, i ≠ i₀ → y i = x i := fun i hi => Function.update_of_ne hi _ _
  have hcomm : ∀ i, y i * y i₀ = y i₀ * y i := by
    intro i
    by_cases hi : i = i₀
    · rw [hi]
    · rw [hy0, hy i hi, mul_add, add_mul, hx i, hη]
  have h1 : superMonomial y (P.erase i₀) = superMonomial x (P.erase i₀) :=
    superMonomial_congr y x _ fun i hi => hy i fun h => hi (by rw [h, Finsupp.erase_same])
  show superMonomial y P = _
  rw [superMonomial_eq_pow_mul_erase y i₀ hcomm P, h1, hy0,
    add_comm (x i₀) η, (show Commute η (x i₀) from (hη (x i₀)).symm).add_pow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' : m ≤ P i₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have h2 : (P - Finsupp.single i₀ m) i₀ = P i₀ - m := by
    rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
  have h3 : (P - Finsupp.single i₀ m).erase i₀ = P.erase i₀ := by
    ext j
    by_cases hj : j = i₀
    · rw [hj, Finsupp.erase_same, Finsupp.erase_same]
    · rw [Finsupp.erase_ne hj, Finsupp.erase_ne hj, Finsupp.tsub_apply,
        Finsupp.single_eq_of_ne hj, tsub_zero]
  rw [superMonomial_eq_pow_mul_erase x i₀ hx (P - Finsupp.single i₀ m), h2, h3]
  have hηm : ∀ r, r * η ^ m = η ^ m * r := fun r => (show Commute r η from hη r).pow_right m
  rw [hηm, ← Nat.cast_comm ((P i₀).choose m) (η ^ m * x i₀ ^ (P i₀ - m))]
  simp only [mul_assoc]

end

section

variable {I D V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Repeated insertion of one class. If adding the letter `i₀` once acts on the values by the
scalar `δ` plus `z⁻¹ N`, then adding it `m` times, with the binomial factor, acts by the `m`-th
divided power of that operator. -/
theorem choose_smul_add_single (f : (I →₀ ℕ) → ℕ → V) (i₀ : I) (δ : ℂ) (N : V →ₗ[ℂ] V)
    (hf : ∀ P j, ((P i₀ : ℂ) + 1) • f (P + Finsupp.single i₀ 1) j =
      δ • f P j + if j = 0 then 0 else N (f P (j - 1)))
    (P : I →₀ ℕ) (m : ℕ) : ∀ J : ℕ,
    (((P i₀ + m).choose m : ℕ) : ℂ) • f (P + Finsupp.single i₀ m) J =
      ∑ p ∈ Finset.antidiagonal m, ((p.1.factorial : ℂ)⁻¹ * δ ^ p.1 * (p.2.factorial : ℂ)⁻¹) •
        if p.2 ≤ J then (N ^ p.2) (f P (J - p.2)) else 0 := by
  induction m with
  | zero =>
    intro J
    simp
  | succ m ih =>
    intro J
    let U : ℕ → ℕ → V := fun j J => if j ≤ J then (N ^ j) (f P (J - j)) else 0
    let c : ℕ → ℂ := fun i => (i.factorial : ℂ)⁻¹ * δ ^ i
    let d : ℕ → ℂ := fun j => (j.factorial : ℂ)⁻¹
    have hc : ∀ i : ℕ, ((i : ℂ) + 1) * c (i + 1) = δ * c i := by
      intro i
      have h1 : ((i.factorial : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
      have h2 : ((i : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero i
      dsimp only [c]
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one, pow_succ]
      field_simp
    have hd : ∀ j : ℕ, ((j : ℂ) + 1) * d (j + 1) = d j := by
      intro i
      have h1 : ((i.factorial : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
      have h2 : ((i : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero i
      dsimp only [d]
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
      field_simp
    have hU : ∀ j J, U (j + 1) J = if J = 0 then 0 else N (U j (J - 1)) := by
      intro j J
      dsimp only [U]
      by_cases hJ : J = 0
      · rw [ite_eq_left hJ, ite_eq_right (by omega)]
      · rw [ite_eq_right hJ]
        by_cases hj : j + 1 ≤ J
        · rw [ite_eq_left hj, ite_eq_left (by omega), pow_succ', mul_apply_eq_comp,
            show J - (j + 1) = J - 1 - j by omega]
        · rw [ite_eq_right hj, ite_eq_right (by omega), map_zero]
    have hm : ((m : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero m
    refine smul_right_injective V hm ?_
    show ((m : ℂ) + 1) • _ = ((m : ℂ) + 1) •
      ∑ p ∈ Finset.antidiagonal (m + 1), (c p.1 * d p.2) • U p.2 J
    -- the left side
    have hP : P + Finsupp.single i₀ (m + 1) =
        P + Finsupp.single i₀ m + Finsupp.single i₀ 1 := by
      rw [add_assoc, ← Finsupp.single_add]
    have hPm : ((P + Finsupp.single i₀ m) i₀ : ℂ) = (P i₀ : ℂ) + m := by
      rw [Finsupp.add_apply, Finsupp.single_eq_same, Nat.cast_add]
    have hchoose : ((m : ℂ) + 1) * (((P i₀ + (m + 1)).choose (m + 1) : ℕ) : ℂ) =
        (((P i₀ + m).choose m : ℕ) : ℂ) * ((P i₀ : ℂ) + m + 1) := by
      have h := Nat.add_one_mul_choose_eq (P i₀ + m) m
      have h' := congrArg (Nat.cast (R := ℂ)) h
      push_cast at h'
      rw [show P i₀ + (m + 1) = P i₀ + m + 1 by omega]
      linear_combination -h'
    have hL : ((m : ℂ) + 1) • (((P i₀ + (m + 1)).choose (m + 1) : ℕ) : ℂ) •
          f (P + Finsupp.single i₀ (m + 1)) J =
        δ • ((((P i₀ + m).choose m : ℕ) : ℂ) • f (P + Finsupp.single i₀ m) J) +
          if J = 0 then 0 else
            N ((((P i₀ + m).choose m : ℕ) : ℂ) • f (P + Finsupp.single i₀ m) (J - 1)) := by
      rw [smul_smul, hchoose, mul_smul, hP, ← hPm, hf, smul_add, smul_comm]
      congr 1
      split_ifs
      · exact smul_zero _
      · rw [map_smul]
    rw [hL, ih J, ih (J - 1)]
    -- the right side
    have hR : ((m : ℂ) + 1) • ∑ p ∈ Finset.antidiagonal (m + 1), (c p.1 * d p.2) • U p.2 J =
        ∑ p ∈ Finset.antidiagonal (m + 1), (((p.1 : ℂ) * c p.1) * d p.2) • U p.2 J +
          ∑ p ∈ Finset.antidiagonal (m + 1), (c p.1 * ((p.2 : ℂ) * d p.2)) • U p.2 J := by
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp' : (p.1 : ℂ) + p.2 = m + 1 := by
        exact_mod_cast Finset.mem_antidiagonal.mp hp
      rw [smul_smul, ← add_smul, ← hp']
      congr 1
      ring
    rw [hR, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ']
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_smul, zero_add, Nat.cast_add,
      Nat.cast_one]
    congr 1
    · rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hc, smul_smul, mul_assoc δ (c p.1) (d p.2)]
    · by_cases hJ : J = 0
      · rw [ite_eq_left hJ]
        exact (Finset.sum_eq_zero fun p _ => by rw [hU, ite_eq_left hJ, smul_zero]).symm
      · rw [ite_eq_right hJ, map_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [hd, hU, ite_eq_right hJ, map_smul]

end

end HodgeAtoms
