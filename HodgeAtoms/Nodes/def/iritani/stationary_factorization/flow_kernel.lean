module

public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.twist_hom
public import Mathlib.Algebra.Order.Antidiag.Prod
public import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public noncomputable section

open scoped Classical

namespace HodgeAtoms

/-- The exponential of a sum, coefficient by coefficient. -/
theorem sum_antidiagonal_pow_div_factorial (x y : ℂ) (n : ℕ) :
    ∑ ab ∈ Finset.antidiagonal n, (x ^ ab.1 * (ab.1.factorial : ℂ)⁻¹) *
      (y ^ ab.2 * (ab.2.factorial : ℂ)⁻¹) = (x + y) ^ n * (n.factorial : ℂ)⁻¹ := by
  rw [(Commute.all x y).add_pow', Finset.sum_mul]
  refine Finset.sum_congr rfl fun ab hab => ?_
  obtain rfl : ab.1 + ab.2 = n := Finset.mem_antidiagonal.mp hab
  have h1 : ((ab.1 + ab.2).choose ab.1 : ℂ) * ab.1.factorial * ab.2.factorial =
      (ab.1 + ab.2).factorial := by
    rw [show (ab.1 + ab.2).choose ab.1 = (ab.1 + ab.2).choose ab.2 from by
      rw [← Nat.choose_symm (Nat.le_add_right ab.1 ab.2), Nat.add_sub_cancel_left]]
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial ab.1 ab.2
  have h2 : (ab.1.factorial : ℂ) ≠ 0 := by exact_mod_cast ab.1.factorial_ne_zero
  have h3 : (ab.2.factorial : ℂ) ≠ 0 := by exact_mod_cast ab.2.factorial_ne_zero
  have h4 : ((ab.1 + ab.2).factorial : ℂ) ≠ 0 := by
    exact_mod_cast (ab.1 + ab.2).factorial_ne_zero
  rw [nsmul_eq_mul, ← h1]
  rw [← h1] at h4
  have h5 := left_ne_zero_of_mul (left_ne_zero_of_mul h4)
  field_simp

namespace TwistKernel

variable {G : Type*} [AddCommMonoid G] (T : TwistData G)

/-- The flow of an even variable: for an additive function `κ` on the exponents, the monomial at
`p` is multiplied by the exponential of `κ p` times the variable with exponent `gs`. The function
`σ` counts the powers of that variable. -/
def flow (gs : G) (σ : G →+ ℕ) (hσ : σ gs = 1) (κ : G →+ ℂ) (hK : ∀ p ∈ T.K, p + gs ∈ T.K)
    (hsgnl : ∀ p, T.sgn gs p = 1) (hsgnr : ∀ p, T.sgn p gs = 1)
    (src : G → Finset G) (hsrc : ∀ p (a : ℕ), p ∈ src (p + a • gs)) : TwistKernel T T where
  ker p q := if p + (σ q - σ p) • gs = q then
    κ p ^ (σ q - σ p) * ((σ q - σ p).factorial : ℂ)⁻¹ else 0
  src := src
  mem_src p q _ _ _ _ h := by
    by_cases hq : p + (σ q - σ p) • gs = q
    · have h1 := hsrc p (σ q - σ p)
      rwa [hq] at h1
    · exact absurd (ite_eq_right hq) h
  ker_zero q _ _ := by
    rw [map_zero, map_zero, Nat.sub_zero, zero_add]
    by_cases hq : q = 0
    · subst hq
      rw [map_zero, zero_nsmul, ite_eq_left rfl, ite_eq_left rfl, pow_zero, Nat.factorial_zero,
        Nat.cast_one, inv_one, one_mul]
    · rw [ite_eq_right hq]
      by_cases h : σ q • gs = q
      · have h1 : σ q ≠ 0 := fun h1 => hq (by rw [← h, h1, zero_nsmul])
        rw [ite_eq_left h, zero_pow h1, zero_mul]
      · exact ite_eq_right h
  ker_add p₁ p₂ q h1 h2 _ _ hq hgq := by
    have hσn : ∀ (p : G) (a : ℕ), σ (p + a • gs) - σ p = a := fun p a => by
      rw [map_add, map_nsmul, hσ, smul_eq_mul, mul_one, Nat.add_sub_cancel_left]
    have hKn : ∀ (a : ℕ), ∀ p ∈ T.K, p + a • gs ∈ T.K := by
      intro a
      induction a with
      | zero => exact fun p hp => by rwa [zero_nsmul, add_zero]
      | succ a ih =>
        intro p hp
        rw [succ_nsmul, ← add_assoc]
        exact hK _ (ih p hp)
    have hsl : ∀ (a : ℕ) p, T.sgn (a • gs) p = 1 := by
      intro a p
      induction a with
      | zero => rw [zero_nsmul, T.sgn_zero_left]
      | succ a ih => rw [succ_nsmul, T.sgn_add_left, ih, hsgnl, one_mul]
    have hsr : ∀ (a : ℕ) p, T.sgn p (a • gs) = 1 := by
      intro a p
      induction a with
      | zero => rw [zero_nsmul, T.sgn_zero_right]
      | succ a ih => rw [succ_nsmul, T.sgn_add_right, ih, hsgnr, one_mul]
    obtain ⟨n, hn⟩ : ∃ n, n = σ q - σ (p₁ + p₂) := ⟨_, rfl⟩
    let e : ℕ × ℕ → G × G := fun ab => (p₁ + ab.1 • gs, p₂ + ab.2 • gs)
    have hesum : ∀ ab, (e ab).1 + (e ab).2 = p₁ + p₂ + (ab.1 + ab.2) • gs := fun ab => by
      rw [add_nsmul]
      exact add_add_add_comm _ _ _ _
    rw [← hn]
    by_cases h : p₁ + p₂ + n • gs = q
    · have hg : T.good (p₁ + p₂) := T.good_left _ (n • gs) (h.symm ▸ hgq)
      rw [ite_eq_left hg, ite_eq_left h, map_add κ,
        ← sum_antidiagonal_pow_div_factorial (κ p₁) (κ p₂) n, Finset.mul_sum]
      have hinj : Function.Injective e := by
        intro ab ab' h'
        have h3 := congrArg (fun r : G × G => σ r.1 - σ p₁) h'
        have h4 := congrArg (fun r : G × G => σ r.2 - σ p₂) h'
        dsimp only [e] at h3 h4
        rw [hσn, hσn] at h3 h4
        exact Prod.ext h3 h4
      rw [← Finset.sum_subset (s₁ := (Finset.antidiagonal n).image e)]
      · rw [Finset.sum_image hinj.injOn]
        refine Finset.sum_congr rfl fun ab _ => ?_
        dsimp only [e]
        rw [hσn, hσn, ite_eq_left rfl, ite_eq_left rfl, T.sgn_add_left, T.sgn_add_right, hsl, hsr,
          mul_one, mul_one, mul_assoc]
      · intro r hr
        obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.mp hr
        refine (T.mem_anti _ _).mpr ⟨hKn _ _ h1, hKn _ _ h2, ?_⟩
        rw [hesum, Finset.mem_antidiagonal.mp hab, h]
      · intro r hr hne
        obtain ⟨-, -, h3⟩ := (T.mem_anti _ _).mp hr
        by_cases hr1 : p₁ + (σ r.1 - σ p₁) • gs = r.1
        swap
        · rw [ite_eq_right hr1, mul_zero, zero_mul]
        by_cases hr2 : p₂ + (σ r.2 - σ p₂) • gs = r.2
        swap
        · rw [ite_eq_right hr2, mul_zero]
        refine absurd (Finset.mem_image.mpr ⟨(σ r.1 - σ p₁, σ r.2 - σ p₂), ?_,
          Prod.ext hr1 hr2⟩) hne
        rw [Finset.mem_antidiagonal]
        have h4 := hesum (σ r.1 - σ p₁, σ r.2 - σ p₂)
        have h5 : p₁ + p₂ + (σ r.1 - σ p₁ + (σ r.2 - σ p₂)) • gs = q := by
          rw [← h4, ← h3]
          exact congrArg₂ (· + ·) hr1 hr2
        have h6 := hσn (p₁ + p₂) (σ r.1 - σ p₁ + (σ r.2 - σ p₂))
        rw [h5] at h6
        exact (hn.trans h6).symm
    · rw [ite_eq_right h, mul_zero, ite_self]
      refine Finset.sum_eq_zero fun r hr => ?_
      obtain ⟨-, -, h3⟩ := (T.mem_anti _ _).mp hr
      by_cases hr1 : p₁ + (σ r.1 - σ p₁) • gs = r.1
      swap
      · rw [ite_eq_right hr1, mul_zero, zero_mul]
      by_cases hr2 : p₂ + (σ r.2 - σ p₂) • gs = r.2
      swap
      · rw [ite_eq_right hr2, mul_zero]
      refine absurd ?_ h
      have h4 := hesum (σ r.1 - σ p₁, σ r.2 - σ p₂)
      have h5 : p₁ + p₂ + (σ r.1 - σ p₁ + (σ r.2 - σ p₂)) • gs = q := by
        rw [← h4, ← h3]
        exact congrArg₂ (· + ·) hr1 hr2
      have h6 := hσn (p₁ + p₂) (σ r.1 - σ p₁ + (σ r.2 - σ p₂))
      rw [h5] at h6
      rw [hn, h6, h5]

variable {T}

theorem flow_ker (gs : G) (σ : G →+ ℕ) (hσ : σ gs = 1) (κ : G →+ ℂ)
    (hK : ∀ p ∈ T.K, p + gs ∈ T.K) (hsgnl : ∀ p, T.sgn gs p = 1) (hsgnr : ∀ p, T.sgn p gs = 1)
    (src : G → Finset G) (hsrc : ∀ p a, p ∈ src (p + a • gs)) (p q : G) :
    (flow T gs σ hσ κ hK hsgnl hsgnr src hsrc).ker p q = if p + (σ q - σ p) • gs = q then
      κ p ^ (σ q - σ p) * ((σ q - σ p).factorial : ℂ)⁻¹ else 0 := by
  rfl

theorem flow_src (gs : G) (σ : G →+ ℕ) (hσ : σ gs = 1) (κ : G →+ ℂ)
    (hK : ∀ p ∈ T.K, p + gs ∈ T.K) (hsgnl : ∀ p, T.sgn gs p = 1) (hsgnr : ∀ p, T.sgn p gs = 1)
    (src : G → Finset G) (hsrc : ∀ p a, p ∈ src (p + a • gs)) (q : G) :
    (flow T gs σ hσ κ hK hsgnl hsgnr src hsrc).src q = src q := by
  rfl

end TwistKernel

end HodgeAtoms
