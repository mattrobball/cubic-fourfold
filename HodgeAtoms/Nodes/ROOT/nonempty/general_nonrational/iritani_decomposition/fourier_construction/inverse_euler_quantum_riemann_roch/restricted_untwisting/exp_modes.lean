module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.stage_hom
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public section

open scoped BigOperators

namespace HodgeAtoms.QRR

variable {S : Type*} [Ring S] [Algebra ℂ S] {I : Type*}

/-- The modes of `exp (-X A) J`, where `J r` are the modes of `A ^ r J`, as polynomials in `X`. -/
noncomputable def expModes (J : ℕ → ℤ → I → S) (M : ℕ) (k : ℤ) (a : I) : Polynomial S :=
  ∑ r ∈ Finset.range M, Polynomial.C (((-1) ^ r * (r.factorial : ℂ)⁻¹) • J r k a) *
    Polynomial.X ^ r

theorem expModes_def (J : ℕ → ℤ → I → S) (M : ℕ) (k : ℤ) (a : I) :
    expModes J M k a = ∑ r ∈ Finset.range M,
      Polynomial.C (((-1) ^ r * (r.factorial : ℂ)⁻¹) • J r k a) * Polynomial.X ^ r := by rfl

theorem evalNat_one_expModes (J : ℕ → ℤ → I → S) (M : ℕ) (k : ℤ) (a : I) :
    evalNat 1 (expModes J M k a) =
      ∑ r ∈ Finset.range M, ((-1) ^ r * (r.factorial : ℂ)⁻¹) • J r k a := by
  rw [expModes_def, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_mul, map_pow, evalNat_C, evalNat_X, Nat.cast_one, one_pow, mul_one]

theorem coeff_expModes (J : ℕ → ℤ → I → S) (M : ℕ) (k : ℤ) (a : I)
    (hM : ∀ r, M ≤ r → J r k a = 0) (n : ℕ) :
    (expModes J M k a).coeff n = ((-1) ^ n * (n.factorial : ℂ)⁻¹) • J n k a := by
  rw [expModes_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq (Finset.range M) n]
  split_ifs with h
  · rfl
  · rw [hM n (by simpa using h), smul_zero]

variable [Fintype I] (J : ℕ → ℤ → I → S) (N : ℕ) (p : ℕ → I → I → S)
  (hJ : ∀ r k a, J (r + 1) k a =
    ∑ j ∈ Finset.range (N + 1), ∑ b, p j a b * J r (k + 1 - (j : ℤ)) b)

include hJ in
theorem modes_eventually_zero (M : ℕ) (hM : ∀ k a, J M k a = 0) (r : ℕ) (hr : M ≤ r) :
    ∀ k a, J r k a = 0 := by
  induction r, hr using Nat.le_induction with
  | base => exact hM
  | succ r _ ih =>
    intro k a
    rw [hJ]
    exact Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun b _ => by rw [ih, mul_zero]

include hJ in
theorem modes_parity {dg : I → ℤ} {P : ZMod 2 → AddSubgroup S} (hP : IsSuperParity P)
    (hp0 : ∀ j a b, p j a b ∈ P 0) (hpp : ∀ j a b, p j a b ≠ 0 → (dg a : ZMod 2) = dg b)
    (hJP : ∀ k a, J 0 k a ∈ P (dg a)) (r : ℕ) : ∀ k a, J r k a ∈ P (dg a) := by
  induction r with
  | zero => exact hJP
  | succ r ih =>
    intro k a
    rw [hJ]
    refine sum_mem fun j _ => sum_mem fun b _ => ?_
    by_cases h : p j a b = 0
    · rw [h, zero_mul]
      exact zero_mem _
    · have h1 := hP.mul_mem 0 _ _ _ (hp0 j a b) (ih (k + 1 - (j : ℤ)) b)
      rwa [zero_add, ← hpp j a b h] at h1

include hJ in
theorem modes_mem {𝔫 : AddSubgroup S} (h𝔫 : ∀ x y, x ∈ 𝔫 → x * y ∈ 𝔫) (hp : ∀ j a b, p j a b ∈ 𝔫)
    (r : ℕ) (k : ℤ) (a : I) : J (r + 1) k a ∈ 𝔫 := by
  rw [hJ]
  exact sum_mem fun j _ => sum_mem fun b _ => h𝔫 _ _ (hp j a b)

include hJ in
/-- The linear differential equation of the exponential. -/
theorem derivative_expModes (hpc : ∀ j a b s, p j a b * s = s * p j a b) (M : ℕ)
    (hM : ∀ k a, J M k a = 0) (k : ℤ) (a : I) :
    Polynomial.derivative (expModes J M k a) =
      -∑ j ∈ Finset.range (N + 1), ∑ b, Polynomial.C (p j a b) *
        expModes J M (k + 1 - (j : ℤ)) b := by
  let c : ℕ → ℂ := fun r => (-1) ^ r * (r.factorial : ℂ)⁻¹
  have hc : ∀ r : ℕ, c (r + 1) * ((r + 1 : ℕ) : ℂ) = -c r := by
    intro r
    have h1 : ((r + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
    have h2 : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    simp only [c, Nat.factorial_succ, Nat.cast_mul]
    field_simp
    ring
  have hd : ∀ r, Polynomial.derivative (Polynomial.C (c (r + 1) • J (r + 1) k a) *
      Polynomial.X ^ (r + 1)) = -(Polynomial.C (c r • J (r + 1) k a) * Polynomial.X ^ r) := by
    intro r
    rw [Polynomial.derivative_C_mul_X_pow, Nat.add_sub_cancel, ← neg_mul, ← Polynomial.C_neg,
      ← neg_smul, ← hc]
    congr 2
    have hcast : ∀ (z : ℂ) (m : ℕ) (x : S), (z • x) * (m : S) = (z * (m : ℂ)) • x := fun z m x => by
      rw [← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_comm]
    exact hcast _ _ _
  have h1 : Polynomial.derivative (expModes J M k a) = ∑ r ∈ Finset.range (M + 1),
      Polynomial.derivative (Polynomial.C (c r • J r k a) * Polynomial.X ^ r) := by
    rw [Finset.sum_range_succ, hM, smul_zero, Polynomial.C_0, zero_mul, Polynomial.derivative_zero,
      add_zero, expModes_def, Polynomial.derivative_sum]
  rw [h1, Finset.sum_range_succ', Finset.sum_congr rfl fun r _ => hd r]
  simp only [pow_zero, mul_one, Polynomial.derivative_C, add_zero, Finset.sum_neg_distrib]
  congr 1
  simp only [expModes_def, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hJ, Finset.smul_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.smul_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_assoc, ← Polynomial.C_mul, mul_smul_comm]

/-- A product of polynomials with coefficients in a nilpotent ideal vanishes. -/
theorem poly_prod_eq_zero {𝔫 : AddSubgroup S} (L : ℕ)
    (h𝔫 : ∀ l : List S, L ≤ l.length → (∀ x ∈ l, x ∈ 𝔫) → l.prod = 0) (l : List (Polynomial S))
    (hl : ∀ f ∈ l, ∀ n, f.coeff n ∈ 𝔫) (hL : L ≤ l.length) : l.prod = 0 := by
  have key : ∀ l : List (Polynomial S), (∀ f ∈ l, ∀ n, f.coeff n ∈ 𝔫) → ∀ (n : ℕ) (s : List S),
      (∀ x ∈ s, x ∈ 𝔫) → L ≤ s.length + l.length → s.prod * l.prod.coeff n = 0 := by
    intro l
    induction l with
    | nil =>
      intro _ n s hs h
      rw [h𝔫 s (by simpa using h) hs, zero_mul]
    | cons f l ih =>
      intro hf n s hs h
      rw [List.prod_cons, Polynomial.coeff_mul, Finset.mul_sum]
      refine Finset.sum_eq_zero fun x _ => ?_
      have h1 := ih (fun g hg => hf g (List.mem_cons_of_mem _ hg)) x.2 (s ++ [f.coeff x.1])
        (fun y hy => by
          rcases List.mem_append.mp hy with hy | hy
          · exact hs y hy
          · rw [List.mem_singleton.mp hy]
            exact hf f List.mem_cons_self _) (by
          simp only [List.length_append, List.length_cons, List.length_nil] at h ⊢
          omega)
      rwa [List.prod_append, List.prod_singleton, mul_assoc] at h1
  ext n
  have h := key l hl n [] (by simp) (by simpa using hL)
  simpa using h

end HodgeAtoms.QRR
