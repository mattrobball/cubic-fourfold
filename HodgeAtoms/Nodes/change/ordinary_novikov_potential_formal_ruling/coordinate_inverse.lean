module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

public section

namespace HodgeAtoms.FormalRuling

open Finsupp
open scoped Classical

variable {I B : Type*} [Ring B]

/-- The coordinate formula for the inverse change of finite inputs along a shifted
primary system. -/
theorem finiteLoop_coordinate_inverse [Fintype I]
    (Z φ : (ℕ × I →₀ B) →ₗ[B] (ℕ × I →₀ B))
    (c : ℕ → I → I → B)
    (hZ : ∀ (k : ℕ) (a : I), Z (single (k, a) (1 : B)) = single (k + 1, a) (1 : B))
    (base : ∀ (a : I), φ (single (0, a) (1 : B)) = single (0, a) (1 : B))
    (step : ∀ (k : ℕ) (a : I),
      φ (single (k + 1, a) (1 : B)) = Z (φ (single (k, a) (1 : B))) -
        ∑ f, c k a f • single (0, f) (1 : B)) :
    ∀ (k : ℕ) (a : I) (n : ℕ) (b : I),
      φ (single (k, a) (1 : B)) (n, b) =
        (if n = k ∧ b = a then (1 : B) else 0) +
        (if n < k then -c (k - n - 1) a b else 0) := by
  have hZ_zero : ∀ (v : ℕ × I →₀ B) (b : I), Z v (0, b) = 0 := by
    intro v b
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv =>
        simp only [map_add, Finsupp.add_apply, hu, hv, add_zero]
    | single x t =>
        obtain ⟨k, a⟩ := x
        rw [← Finsupp.smul_single_one (k, a) t, map_smul, Finsupp.smul_apply, hZ k a]
        have hne : (k + 1, a) ≠ (0, b) := by
          intro h
          exact Nat.succ_ne_zero k (congrArg Prod.fst h)
        simp [Finsupp.single_apply, hne]
  have hZ_succ : ∀ (v : ℕ × I →₀ B) (n : ℕ) (b : I),
      Z v (n + 1, b) = v (n, b) := by
    intro v n b
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv =>
        simp only [map_add, Finsupp.add_apply, hu, hv]
    | single x t =>
        obtain ⟨k, a⟩ := x
        rw [← Finsupp.smul_single_one (k, a) t, map_smul, Finsupp.smul_apply, hZ k a]
        rw [Finsupp.smul_apply]
        simp only [Finsupp.single_apply]
        congr 1
        by_cases hk : k = n
        · by_cases ha : a = b
          · have h1 : (k + 1, a) = (n + 1, b) := by rw [hk, ha]
            have h2 : (k, a) = (n, b) := by rw [hk, ha]
            simp [h1, h2]
          · have h1 : (k + 1, a) ≠ (n + 1, b) := by
              intro h
              exact ha (Prod.ext_iff.mp h).2
            have h2 : (k, a) ≠ (n, b) := by
              intro h
              exact ha (Prod.ext_iff.mp h).2
            simp [h1, h2]
        · have h1 : (k + 1, a) ≠ (n + 1, b) := by
            intro h
            have hkg : k + 1 = n + 1 := congrArg Prod.fst h
            exact hk (by omega)
          have h2 : (k, a) ≠ (n, b) := by
            intro h
            exact hk (congrArg Prod.fst h)
          simp [h1, h2]
  intro k
  induction k with
  | zero =>
      intro a n b
      rw [base a]
      cases n with
      | zero =>
          by_cases hb : b = a
          · subst hb
            simp [Finsupp.single_apply]
          · have hne : (0, a) ≠ (0, b) := by
              intro h
              exact hb (Prod.ext_iff.mp h).2.symm
            simp [Finsupp.single_apply, hne, hb]
      | succ n =>
          have hne : (0, a) ≠ (n + 1, b) := by
            intro h
            exact Nat.succ_ne_zero n (congrArg Prod.fst h).symm
          simp [Finsupp.single_apply, hne]
  | succ k ih =>
      intro a
      have hsum : ∀ (n : ℕ) (b : I),
          (∑ f, c k a f • single (0, f) (1 : B)) (n, b) =
            if n = 0 then c k a b else 0 := by
        intro n b
        have hlap :
            (∑ f, c k a f • single (0, f) (1 : B)) (n, b) =
              (Finsupp.lapply (R := B) (n, b) :
                (ℕ × I →₀ B) →ₗ[B] B)
                (∑ f, c k a f • single (0, f) (1 : B)) :=
          (Finsupp.lapply_apply (R := B) (n, b)
            (∑ f, c k a f • single (0, f) (1 : B))).symm
        rw [hlap, map_sum]
        simp only [Finsupp.lapply_apply, Finsupp.smul_single,
          Finsupp.single_apply, smul_eq_mul, mul_one]
        by_cases hn : n = 0
        · subst n
          rw [Finset.sum_eq_single b]
          · simp
          · intro f _ hf
            have hne : (0, f) ≠ (0, b) := by
              intro h
              exact hf (Prod.ext_iff.mp h).2
            simp [hne]
          · intro hb
            exact absurd (Finset.mem_univ b) hb
        · rw [if_neg hn]
          apply Finset.sum_eq_zero
          intro f _
          have hne : (0, f) ≠ (n, b) := by
            intro h
            exact hn (congrArg Prod.fst h).symm
          simp [hne]
      intro n b
      cases n with
      | zero =>
          rw [step k a, Finsupp.sub_apply, hZ_zero (φ (single (k, a) (1 : B))) b]
          have hs : (∑ f, c k a f • single (0, f) (1 : B)) (0, b) = c k a b := by
            simpa using hsum 0 b
          rw [hs]
          have h1 : ¬ (0 = k + 1 ∧ b = a) := by
            rintro ⟨h, _⟩
            omega
          have h2 : 0 < k + 1 := by omega
          have h3 : k + 1 - 0 - 1 = k := by omega
          simp [h1, h2, h3]
      | succ m =>
          rw [step k a, Finsupp.sub_apply,
            hZ_succ (φ (single (k, a) (1 : B))) m b]
          have hs : (∑ f, c k a f • single (0, f) (1 : B)) (m + 1, b) = 0 := by
            have h := hsum (m + 1) b
            simpa using h
          rw [hs, sub_zero, ih a m b]
          by_cases hlt : m < k
          · have hlt' : m + 1 < k + 1 := by omega
            have hsub : k + 1 - (m + 1) - 1 = k - m - 1 := by omega
            have hmk : ¬ (m = k ∧ b = a) := by
              rintro ⟨h, _⟩
              omega
            have hmk' : ¬ (m + 1 = k + 1 ∧ b = a) := by
              rintro ⟨h, _⟩
              omega
            rw [if_pos hlt, if_pos hlt', if_neg hmk, if_neg hmk', hsub]
          · have hlt' : ¬ (m + 1 < k + 1) := by omega
            rw [if_neg hlt, if_neg hlt']
            by_cases hmeq : m = k
            · subst hmeq
              simp
            · have hmeq' : m + 1 ≠ k + 1 := by omega
              simp [hmeq, hmeq']

end HodgeAtoms.FormalRuling
