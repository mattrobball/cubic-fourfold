module

public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.flow_kernel
public import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Tactic.Ring

public noncomputable section

open scoped Classical

namespace HodgeAtoms

variable {G : Type*} [AddCommMonoid G] {T : TwistData G}

/-- The product of a series with one exponent `p` and a series with one exponent `gs`, when the
exponent `gs` has no signs and no parity. -/
theorem TwistSeries.coeff_mul_of_single (gs : G) (hsgnr : ∀ p, T.sgn p gs = 1)
    (hgood : ∀ g, T.good g → T.good (g + gs)) (f η : TwistSeries T) (p : G) (c a : ℂ)
    (hf : ∀ g, f.coeff g = if g = p then c else 0)
    (hη : ∀ g, η.coeff g = if g = gs then a else 0) (g : G) :
    (f * η).coeff g = if g = p + gs then c * a else 0 := by
  have hc : ¬ (p ∈ T.K ∧ T.good p) → c = 0 := fun h => by
    have h1 := f.coeff_eq_zero p h
    rwa [hf, ite_eq_left rfl] at h1
  have ha : ¬ (gs ∈ T.K ∧ T.good gs) → a = 0 := fun h => by
    have h1 := η.coeff_eq_zero gs h
    rwa [hη, ite_eq_left rfl] at h1
  by_cases hg : g ∈ T.K ∧ T.good g
  · rw [TwistSeries.coeff_mul _ _ hg]
    by_cases hgp : g = p + gs
    · rw [ite_eq_left hgp, Finset.sum_eq_single (p, gs)]
      · rw [hsgnr, hf, hη, ite_eq_left rfl, ite_eq_left rfl, one_mul]
      · intro x _ hx
        by_cases h1 : x.1 = p
        · have h2 : ¬ x.2 = gs := fun h2 => hx (Prod.ext h1 h2)
          rw [hη, ite_eq_right h2, mul_zero]
        · rw [hf, ite_eq_right h1, mul_zero, zero_mul]
      · intro hn
        rw [hsgnr, hf, hη, ite_eq_left rfl, ite_eq_left rfl, one_mul]
        by_cases h1 : p ∈ T.K ∧ T.good p
        · have h2 : ¬ (gs ∈ T.K ∧ T.good gs) := fun h2 =>
            hn ((T.mem_anti _ _).mpr ⟨h1.1, h2.1, hgp.symm⟩)
          rw [ha h2, mul_zero]
        · rw [hc h1, zero_mul]
    · rw [ite_eq_right hgp]
      refine Finset.sum_eq_zero fun x hx => ?_
      obtain ⟨-, -, h3⟩ := (T.mem_anti _ _).mp hx
      by_cases h1 : x.1 = p
      · have h2 : ¬ x.2 = gs := fun h2 => hgp (by rw [← h3, h1, h2])
        rw [hη, ite_eq_right h2, mul_zero]
      · rw [hf, ite_eq_right h1, mul_zero, zero_mul]
  · rw [TwistSeries.coeff_eq_zero _ g hg]
    by_cases hgp : g = p + gs
    · rw [ite_eq_left hgp]
      by_cases h1 : p ∈ T.K ∧ T.good p
      · have h2 : ¬ (gs ∈ T.K ∧ T.good gs) := fun h2 =>
          hg ⟨hgp ▸ T.K.add_mem h1.1 h2.1, hgp ▸ hgood p h1.2⟩
        rw [ha h2, mul_zero]
      · rw [hc h1, zero_mul]
    · rw [ite_eq_right hgp]

theorem TwistSeries.coeff_mul_pow_of_single (gs : G) (hsgnr : ∀ p, T.sgn p gs = 1)
    (hgood : ∀ g, T.good g → T.good (g + gs)) (f η : TwistSeries T) (p : G) (c a : ℂ)
    (hf : ∀ g, f.coeff g = if g = p then c else 0)
    (hη : ∀ g, η.coeff g = if g = gs then a else 0) (i : ℕ) (g : G) :
    (f * η ^ i).coeff g = if g = p + i • gs then c * a ^ i else 0 := by
  induction i generalizing g with
  | zero => rw [pow_zero, mul_one, hf, zero_nsmul, add_zero, pow_zero, mul_one]
  | succ i ih =>
    rw [pow_succ, ← mul_assoc,
      TwistSeries.coeff_mul_of_single gs hsgnr hgood (f * η ^ i) η (p + i • gs) (c * a ^ i) a ih hη,
      succ_nsmul, add_assoc, pow_succ, mul_assoc]

/-- The flow multiplies a series with one exponent `p` by the exponential of `δ • η`, when `η` has
the one exponent `gs` with coefficient `a`, and the flow has the rate `κ p = δ * a`. -/
theorem TwistKernel.flow_hom_coeff (gs : G) (σ : G →+ ℕ) (hσ : σ gs = 1) (κ : G →+ ℂ)
    (hK : ∀ p ∈ T.K, p + gs ∈ T.K) (hsgnl : ∀ p, T.sgn gs p = 1) (hsgnr : ∀ p, T.sgn p gs = 1)
    (src : G → Finset G) (hsrc : ∀ p a, p ∈ src (p + a • gs))
    (hgood : ∀ g, T.good g → T.good (g + gs)) (f η : TwistSeries T) (p : G) (c a δ : ℂ)
    (hf : ∀ g, f.coeff g = if g = p then c else 0)
    (hη : ∀ g, η.coeff g = if g = gs then a else 0) (hκ : κ p = δ * a) (g : G) :
    ((TwistKernel.flow T gs σ hσ κ hK hsgnl hsgnr src hsrc).hom f).coeff g =
      ∑ᶠ i : ℕ, ((i.factorial : ℂ)⁻¹ * δ ^ i) * (f * η ^ i).coeff g := by
  by_cases hg : g ∈ T.K ∧ T.good g
  swap
  · rw [TwistSeries.coeff_eq_zero _ g hg]
    exact (finsum_eq_zero_of_forall_eq_zero fun i => by
      rw [TwistSeries.coeff_eq_zero _ g hg, mul_zero]).symm
  have hσi : ∀ i : ℕ, g = p + i • gs → σ g - σ p = i := fun i h => by
    rw [h, map_add, map_nsmul, hσ, smul_eq_mul, mul_one, Nat.add_sub_cancel_left]
  rw [TwistKernel.hom_coeff _ f hg, finsum_eq_single _ (σ g - σ p) fun i hi => by
    rw [TwistSeries.coeff_mul_pow_of_single gs hsgnr hgood f η p c a hf hη,
      ite_eq_right fun h => hi (hσi i h).symm, mul_zero],
    TwistSeries.coeff_mul_pow_of_single gs hsgnr hgood f η p c a hf hη, Finset.sum_eq_single p]
  · rw [TwistKernel.flow_ker, hf, ite_eq_left rfl]
    by_cases h : p + (σ g - σ p) • gs = g
    · rw [ite_eq_left h, ite_eq_left h.symm, hκ, mul_pow]
      ring
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), zero_mul, mul_zero]
  · intro q _ hq
    rw [hf, ite_eq_right hq, mul_zero]
  · intro hn
    rw [hf, ite_eq_left rfl]
    by_cases h : p ∈ T.K ∧ T.good p
    · by_cases hk : (TwistKernel.flow T gs σ hσ κ hK hsgnl hsgnr src hsrc).ker p g = 0
      · rw [hk, zero_mul]
      · exact absurd (TwistKernel.mem_src _ p g h.1 h.2 hg.1 hg.2 hk) hn
    · have h1 := f.coeff_eq_zero p h
      rw [hf, ite_eq_left rfl] at h1
      rw [h1, mul_zero]

end HodgeAtoms
