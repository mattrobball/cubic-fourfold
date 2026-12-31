module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.dual_matrices
public import Mathlib.Algebra.Algebra.Defs
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

public section

open scoped BigOperators

namespace HodgeAtoms.QRR

theorem alternating_factorial_sum (m : ℕ) :
    ∑ x ∈ Finset.HasAntidiagonal.antidiagonal m,
      ((-1 : ℂ) ^ x.1 * (x.1.factorial : ℂ)⁻¹) * (x.2.factorial : ℂ)⁻¹ =
        if m = 0 then 1 else 0 := by
  have h := Int.alternating_sum_range_choose (n := m)
  have h1 : ∑ i ∈ Finset.range (m + 1), (-1 : ℂ) ^ i * (m.choose i : ℂ) =
      if m = 0 then 1 else 0 := by
    have h2 := congrArg (fun x : ℤ => (x : ℂ)) h
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast, Int.cast_ite, Int.cast_zero] at h2
    exact h2
  have hm : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have h3 : ∀ i ∈ Finset.range (m + 1), ((-1 : ℂ) ^ i * (i.factorial : ℂ)⁻¹) *
      ((m - i).factorial : ℂ)⁻¹ = (m.factorial : ℂ)⁻¹ * ((-1 : ℂ) ^ i * (m.choose i : ℂ)) := by
    intro i hi
    rw [Nat.cast_choose ℂ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
    have h4 : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have h5 : ((m - i).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
  rw [Finset.sum_congr rfl h3, ← Finset.mul_sum, h1]
  split_ifs with h0
  · subst h0
    simp
  · simp

variable {H : Type*} [Ring H] [Algebra ℂ H]

theorem lambdaConst_mul_left (c x : ℂ) (k : ℕ) :
    lambdaConst (c * x) k = lambdaConst c 0 * lambdaConst x k := by
  rw [lambdaConst_mul, zero_add]

theorem lambdaConst_zero (k : ℕ) : lambdaConst 0 k = 0 := by
  rw [lambdaConst_def, Polynomial.monomial_zero_right, Polynomial.C_0]

theorem lambdaConst_sum {α : Type*} (s : Finset α) (g : α → ℂ) (k : ℕ) :
    lambdaConst (∑ x ∈ s, g x) k = ∑ x ∈ s, lambdaConst (g x) k := by
  simp only [lambdaConst_def, map_sum]

/-- The product of the exponentials of `-u T` and `u T`, for a nilpotent polynomial `T`, tested against
a linear form. -/
theorem exp_mul_exp_neg_form (D : ℕ) (T : Polynomial H) (hT : T ^ (D + 1) = 0)
    (hTD : ∀ r i, D < i → (T ^ r).coeff i = 0) (f : H →ₗ[ℂ] ℂ) :
    ∑ x ∈ Finset.range (D + 1) ×ˢ Finset.range (D + 1),
      ∑ y ∈ Finset.range (D + 1) ×ˢ Finset.range (D + 1),
        lambdaConst (((-1) ^ x.1 * (x.1.factorial : ℂ)⁻¹) * (y.1.factorial : ℂ)⁻¹ *
          f ((T ^ x.1).coeff x.2 * (T ^ y.1).coeff y.2)) (x.2 + y.2) *
            Polynomial.X ^ (x.1 + y.1) = lambdaConst (f 1) 0 := by
  let g : ℕ → Polynomial (Polynomial ℂ) := fun m =>
    ∑ p ∈ Finset.range (D + 1), lambdaConst (f ((T ^ m).coeff p)) p
  let F : ℕ → ℕ → Polynomial (Polynomial ℂ) := fun r s =>
    lambdaConst (((-1) ^ r * (r.factorial : ℂ)⁻¹) * (s.factorial : ℂ)⁻¹) 0 *
      (g (r + s) * Polynomial.X ^ (r + s))
  have h1 : ∀ r s, ∑ p ∈ Finset.range (D + 1), ∑ q ∈ Finset.range (D + 1),
      lambdaConst (((-1) ^ r * (r.factorial : ℂ)⁻¹) * (s.factorial : ℂ)⁻¹ *
          f ((T ^ r).coeff p * (T ^ s).coeff q)) (p + q) * Polynomial.X ^ (r + s) = F r s := by
    intro r s
    have h := sum_coeff_mul D (T ^ r) (T ^ s) (hTD r) (hTD s)
      (fun i hi => by rw [← pow_add]; exact hTD _ i hi) f
      (((-1) ^ r * (r.factorial : ℂ)⁻¹) * (s.factorial : ℂ)⁻¹)
    simp only [← Finset.sum_mul]
    rw [← h, ← pow_add]
    simp only [F, g, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [lambdaConst_mul_left _ (f _), mul_assoc]
  have hg : ∀ m, D < m → g m = 0 := fun m hm => by
    have h : T ^ m = 0 := by
      rw [← Nat.sub_add_cancel (Nat.succ_le_of_lt hm), pow_add]
      rw [show T ^ (D.succ) = 0 from hT, mul_zero]
    exact Finset.sum_eq_zero fun p _ => by
      rw [h, Polynomial.coeff_zero, map_zero, lambdaConst_zero]
  have h2 : ∑ x ∈ Finset.range (D + 1) ×ˢ Finset.range (D + 1),
      ∑ y ∈ Finset.range (D + 1) ×ˢ Finset.range (D + 1),
        lambdaConst (((-1) ^ x.1 * (x.1.factorial : ℂ)⁻¹) * (y.1.factorial : ℂ)⁻¹ *
          f ((T ^ x.1).coeff x.2 * (T ^ y.1).coeff y.2)) (x.2 + y.2) *
            Polynomial.X ^ (x.1 + y.1) =
      ∑ x ∈ Finset.range (D + 1) ×ˢ Finset.range (D + 1), F x.1 x.2 := by
    simp only [Finset.sum_product]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => h1 r s
  have h3 : ∑ x ∈ Finset.range (D + 1) ×ˢ Finset.range (D + 1), F x.1 x.2 =
      ∑ m ∈ Finset.range (D + 1), ∑ x ∈ Finset.HasAntidiagonal.antidiagonal m, F x.1 x.2 := by
    have h4 : ∑ m ∈ Finset.range (D + 1), ∑ x ∈ Finset.HasAntidiagonal.antidiagonal m, F x.1 x.2 =
        ∑ x ∈ (Finset.range (D + 1) ×ˢ Finset.range (D + 1)).filter fun x => x.1 + x.2 ≤ D,
          F x.1 x.2 := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (D + 1))
        (g := fun x : ℕ × ℕ => x.1 + x.2) fun x hx => by
          simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
          omega]
      refine Finset.sum_congr rfl fun m hm => Finset.sum_congr ?_ fun _ _ => rfl
      ext x
      simp only [Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range] at hm ⊢
      omega
    rw [h4]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hx' => ?_
    have h5 : D < x.1 + x.2 := by
      by_contra h
      exact hx' (Finset.mem_filter.mpr ⟨hx, not_lt.mp h⟩)
    simp only [F]
    rw [hg _ h5, zero_mul, mul_zero]
  have h6 : ∀ m, ∑ x ∈ Finset.HasAntidiagonal.antidiagonal m, F x.1 x.2 =
      if m = 0 then g 0 else 0 := by
    intro m
    have h7 : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal m, F x.1 x.2 =
        lambdaConst (((-1 : ℂ) ^ x.1 * (x.1.factorial : ℂ)⁻¹) * (x.2.factorial : ℂ)⁻¹) 0 *
          (g m * Polynomial.X ^ m) := fun x hx => by
      simp only [F]
      rw [Finset.HasAntidiagonal.mem_antidiagonal.mp hx]
    rw [Finset.sum_congr rfl h7, ← Finset.sum_mul, ← lambdaConst_sum, alternating_factorial_sum]
    split_ifs with h0
    · subst h0
      rw [← algebraMap_eq_lambdaConst, map_one, one_mul, pow_zero, mul_one]
    · rw [lambdaConst_zero, zero_mul]
  rw [h2, h3, Finset.sum_congr rfl fun m _ => h6 m, Finset.sum_ite_eq' (Finset.range (D + 1)) 0,
    ite_eq_left (Finset.mem_range.mpr (Nat.succ_pos D))]
  simp only [g, pow_zero]
  rw [Finset.sum_eq_single 0]
  · rw [Polynomial.coeff_one_zero]
  · intro p _ hp
    rw [Polynomial.coeff_one, ite_eq_right hp, map_zero, lambdaConst_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos D)) h

/-- The three-point numbers in degree zero, paired with the dual output classes: the class at the first
two points is returned. -/
theorem three_point_output {I : Type*} [Fintype I] [DecidableEq I] (φ : Module.Basis I ℂ H)
    (φd : I → H) (J : H →ₗ[ℂ] ℂ) (hδ : ∀ i j, J (φ j * φd i) = if j = i then 1 else 0)
    (deg : I → ℕ) (D : ℕ) (T : Polynomial H) (hT : T ^ (D + 1) = 0)
    (hTD : ∀ r i, D < i → (T ^ r).coeff i = 0) (hTc : ∀ r p x, (T ^ r).coeff p * x =
      x * (T ^ r).coeff p) (z : H)
    (hz : ∀ r q e, (-1) ^ deg e * J ((T ^ r).coeff q * z * φ e) = J (φ e * ((T ^ r).coeff q * z)))
    (γ : I → I → Polynomial (Polynomial ℂ))
    (hγ : ∀ b e, γ b e = ∑ y ∈ Finset.range (D + 1) ×ˢ Finset.range (D + 1),
      lambdaConst ((-1) ^ y.1 * (y.1.factorial : ℂ)⁻¹) y.2 * Polynomial.X ^ y.1 *
        algebraMap ℂ (Polynomial (Polynomial ℂ)) (φ.repr ((T ^ y.1).coeff y.2 * φd e) b)) (b : I) :
    ∑ e, (-1) ^ deg e * (γ b e * ∑ r ∈ Finset.range (D + 1), ∑ q ∈ Finset.range (D + 1),
      lambdaConst ((r.factorial : ℂ)⁻¹ * J (z * φ e * (T ^ r).coeff q)) q * Polynomial.X ^ r) =
        algebraMap ℂ (Polynomial (Polynomial ℂ)) (φ.repr z b) := by
  let f : H →ₗ[ℂ] ℂ := (Finsupp.lapply b).comp
    (φ.repr.toLinearMap.comp (LinearMap.mulRight ℂ z))
  have hf : ∀ h, f h = φ.repr (h * z) b := fun h => rfl
  have h := exp_mul_exp_neg_form D T hT hTD f
  rw [hf, one_mul, ← algebraMap_eq_lambdaConst] at h
  rw [← h]
  have hbr : ∀ r p s q, ∑ e, (-1) ^ deg e * J (z * φ e * (T ^ s).coeff q) *
      φ.repr ((T ^ r).coeff p * φd e) b = f ((T ^ r).coeff p * (T ^ s).coeff q) := by
    intro r p s q
    rw [hf, mul_assoc]
    conv_rhs => rw [← dual_expansion φ φd J hδ ((T ^ s).coeff q * z)]
    rw [Finset.mul_sum, map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [mul_smul_comm, map_smul, Finsupp.smul_apply, smul_eq_mul, ← hz, ← hTc]
    simp only [← mul_assoc]
  have hneg : ∀ n : ℕ, (-1 : Polynomial (Polynomial ℂ)) ^ n = lambdaConst ((-1) ^ n) 0 := fun n => by
    rw [← algebraMap_eq_lambdaConst, map_pow, map_neg, map_one]
  have he : ∀ e, (-1) ^ deg e * (γ b e * ∑ r ∈ Finset.range (D + 1), ∑ q ∈ Finset.range (D + 1),
      lambdaConst ((r.factorial : ℂ)⁻¹ * J (z * φ e * (T ^ r).coeff q)) q * Polynomial.X ^ r) =
      ∑ x ∈ Finset.range (D + 1) ×ˢ Finset.range (D + 1),
        ∑ y ∈ Finset.range (D + 1) ×ˢ Finset.range (D + 1),
          lambdaConst (((-1) ^ x.1 * (x.1.factorial : ℂ)⁻¹) * (y.1.factorial : ℂ)⁻¹ *
            ((-1) ^ deg e * J (z * φ e * (T ^ y.1).coeff y.2) *
              φ.repr ((T ^ x.1).coeff x.2 * φd e) b)) (x.2 + y.2) *
            Polynomial.X ^ (x.1 + y.1) := by
    intro e
    rw [hγ, ← Finset.sum_product', Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h1 : lambdaConst (((-1) ^ x.1 * (x.1.factorial : ℂ)⁻¹) * (y.1.factorial : ℂ)⁻¹ *
            ((-1) ^ deg e * J (z * φ e * (T ^ y.1).coeff y.2) *
              φ.repr ((T ^ x.1).coeff x.2 * φd e) b)) (x.2 + y.2) =
        lambdaConst ((-1) ^ deg e) 0 * lambdaConst ((-1) ^ x.1 * (x.1.factorial : ℂ)⁻¹) x.2 *
          lambdaConst (φ.repr ((T ^ x.1).coeff x.2 * φd e) b) 0 *
          lambdaConst ((y.1.factorial : ℂ)⁻¹ * J (z * φ e * (T ^ y.1).coeff y.2)) y.2 := by
      simp only [lambdaConst_mul, zero_add, add_zero]
      congr 1
      ring
    rw [h1, algebraMap_eq_lambdaConst, hneg, pow_add]
    ring
  rw [Finset.sum_congr rfl fun e _ => he e, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_mul, ← lambdaConst_sum, ← Finset.mul_sum, hbr]

end HodgeAtoms.QRR
