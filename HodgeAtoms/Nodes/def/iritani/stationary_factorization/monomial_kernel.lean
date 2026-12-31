module

public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.twist_hom
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Tactic.Ring

public noncomputable section

open scoped Classical

namespace HodgeAtoms

namespace TwistKernel

variable {G G' : Type*} [AddCommMonoid G] [AddCommMonoid G'] (T : TwistData G) (T' : TwistData G')

/-- The change of exponents along an additive map `φ`, with a multiplicative coefficient `χ` which
may vanish: the monomial at `p` goes to `χ p` times the monomial at `φ p`. -/
def monomial (φ : G →+ G') (χ : G → ℂ) (h0 : χ 0 = 1) (hχ : ∀ a b, χ (a + b) = χ a * χ b)
    (hK : ∀ p ∈ T.K, χ p ≠ 0 → φ p ∈ T'.K)
    (hgood : ∀ p ∈ T.K, χ p ≠ 0 → (T'.good (φ p) ↔ T.good p))
    (hsgn : ∀ p q, χ p ≠ 0 → χ q ≠ 0 → T'.sgn (φ p) (φ q) = T.sgn p q)
    (src : G' → Finset G) (hsrc : ∀ p ∈ T.K, χ p ≠ 0 → p ∈ src (φ p)) : TwistKernel T T' where
  ker p q := if φ p = q then χ p else 0
  src := src
  mem_src p q hp _ _ _ h := by
    by_cases hq : φ p = q
    · rw [ite_eq_left hq] at h
      exact hq ▸ hsrc p hp h
    · exact absurd (ite_eq_right hq) h
  ker_zero q _ _ := by
    rw [map_zero, h0]
    by_cases hq : q = 0
    · rw [ite_eq_left hq.symm, ite_eq_left hq]
    · rw [ite_eq_right (Ne.symm hq), ite_eq_right hq]
  ker_add p₁ p₂ q h1 h2 _ _ hq hgq := by
    by_cases hχ1 : χ p₁ = 0
    · rw [hχ, hχ1, zero_mul, ite_self, mul_zero, ite_self]
      exact Finset.sum_eq_zero fun r _ => by rw [ite_self, mul_zero, zero_mul]
    by_cases hχ2 : χ p₂ = 0
    · rw [hχ, hχ2, mul_zero, ite_self, mul_zero, ite_self]
      exact Finset.sum_eq_zero fun r _ => by rw [ite_self, mul_zero]
    have h12 : χ (p₁ + p₂) ≠ 0 := by
      rw [hχ]
      exact mul_ne_zero hχ1 hχ2
    by_cases h : φ (p₁ + p₂) = q
    · have hg : T.good (p₁ + p₂) := (hgood _ (T.K.add_mem h1 h2) h12).mp (h ▸ hgq)
      rw [ite_eq_left hg, ite_eq_left h, Finset.sum_eq_single (φ p₁, φ p₂)]
      · rw [ite_eq_left rfl, ite_eq_left rfl, hsgn _ _ hχ1 hχ2, hχ, mul_assoc]
      · intro r _ hr
        by_cases hr1 : φ p₁ = r.1
        · have hr2 : ¬ φ p₂ = r.2 := fun hr2 => hr (Prod.ext hr1.symm hr2.symm)
          rw [ite_eq_right hr2, mul_zero]
        · rw [ite_eq_right hr1, mul_zero, zero_mul]
      · intro hn
        refine absurd ((T'.mem_anti _ _).mpr ⟨hK _ h1 hχ1, hK _ h2 hχ2, ?_⟩) hn
        rw [← map_add, h]
    · rw [ite_eq_right h, mul_zero, ite_self]
      refine Finset.sum_eq_zero fun r hr => ?_
      obtain ⟨-, -, h3⟩ := (T'.mem_anti _ _).mp hr
      by_cases hr1 : φ p₁ = r.1
      · have hr2 : ¬ φ p₂ = r.2 := fun hr2 => h (by rw [map_add, hr1, hr2, h3])
        rw [ite_eq_right hr2, mul_zero]
      · rw [ite_eq_right hr1, mul_zero, zero_mul]

variable {T T'}

theorem monomial_ker (φ : G →+ G') (χ : G → ℂ) (h0 : χ 0 = 1)
    (hχ : ∀ a b, χ (a + b) = χ a * χ b) (hK : ∀ p ∈ T.K, χ p ≠ 0 → φ p ∈ T'.K)
    (hgood : ∀ p ∈ T.K, χ p ≠ 0 → (T'.good (φ p) ↔ T.good p))
    (hsgn : ∀ p q, χ p ≠ 0 → χ q ≠ 0 → T'.sgn (φ p) (φ q) = T.sgn p q)
    (src : G' → Finset G) (hsrc : ∀ p ∈ T.K, χ p ≠ 0 → p ∈ src (φ p)) (p : G) (q : G') :
    (monomial T T' φ χ h0 hχ hK hgood hsgn src hsrc).ker p q = if φ p = q then χ p else 0 := by
  rfl

theorem monomial_src (φ : G →+ G') (χ : G → ℂ) (h0 : χ 0 = 1)
    (hχ : ∀ a b, χ (a + b) = χ a * χ b) (hK : ∀ p ∈ T.K, χ p ≠ 0 → φ p ∈ T'.K)
    (hgood : ∀ p ∈ T.K, χ p ≠ 0 → (T'.good (φ p) ↔ T.good p))
    (hsgn : ∀ p q, χ p ≠ 0 → χ q ≠ 0 → T'.sgn (φ p) (φ q) = T.sgn p q)
    (src : G' → Finset G) (hsrc : ∀ p ∈ T.K, χ p ≠ 0 → p ∈ src (φ p)) (q : G') :
    (monomial T T' φ χ h0 hχ hK hgood hsgn src hsrc).src q = src q := by
  rfl

end TwistKernel

end HodgeAtoms
