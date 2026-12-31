module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Tactic.Ring

public section

namespace HodgeAtoms

/-- Denominator clearing for a finite weight orbit: clearing denominators by the
least weight `b₀` extends the orbit assignment to a polynomial map. Evaluation at
`0` recovers the least-weight functional; evaluation at a unit `t` is `t^(-b₀)`
times the weighted sum. A vector supported at the least weight gives the constant
polynomial `1`. -/
theorem leaf4_orbitPolynomial
    {KF : Type*} [Field KF] {M : Type*} [AddCommGroup M] [Module KF M]
    (s : Finset ℤ) (ℓ : ℤ → Module.Dual KF M) (b₀ : ℤ)
    (hb₀ : b₀ ∈ s) (hle : ∀ b ∈ s, b₀ ≤ b) :
    ∃ F : M →ₗ[KF] Polynomial KF,
      (∀ v : M, F v =
        ∑ b ∈ s, Polynomial.C (ℓ b v) * Polynomial.X ^ (b - b₀).toNat) ∧
      (∀ v : M, Polynomial.eval 0 (F v) = ℓ b₀ v) ∧
      (∀ (t : KFˣ) (v : M), Polynomial.eval (t : KF) (F v) =
        (t : KF) ^ (-b₀) * ∑ b ∈ s, (t : KF) ^ b * ℓ b v) ∧
      ((∃ v₀ : M, ℓ b₀ v₀ = 1 ∧ ∀ b ∈ s, b ≠ b₀ → ℓ b v₀ = 0) →
        ∃ v : M, F v = 1) := by
  refine ⟨⟨⟨fun v => ∑ b ∈ s, Polynomial.C (ℓ b v) * Polynomial.X ^ (b - b₀).toNat, ?_⟩, ?_⟩,
    fun v => rfl, ?_, ?_, ?_⟩
  · intro v w
    simp only [map_add, add_mul]
    rw [Finset.sum_add_distrib]
  · intro c v
    simp only [map_smul, RingHom.id_apply, smul_eq_mul, map_mul, Polynomial.smul_eq_C_mul,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  · intro v
    show Polynomial.eval 0
      (∑ b ∈ s, Polynomial.C (ℓ b v) * Polynomial.X ^ (b - b₀).toNat) = ℓ b₀ v
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    rw [Finset.sum_eq_single b₀]
    · simp
    · intro b hb hbne
      have hle' := hle b hb
      have hne : (b - b₀).toNat ≠ 0 := by
        intro h0
        have hle0 : b - b₀ ≤ 0 := Int.toNat_eq_zero.mp h0
        apply hbne
        omega
      simp [hne]
    · intro hnot
      exact absurd hb₀ hnot
  · intro t v
    have ht : (t : KF) ≠ 0 := Units.ne_zero t
    show Polynomial.eval (t : KF)
      (∑ b ∈ s, Polynomial.C (ℓ b v) * Polynomial.X ^ (b - b₀).toNat) =
      (t : KF) ^ (-b₀) * ∑ b ∈ s, (t : KF) ^ b * ℓ b v
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    have hcast : ((b - b₀).toNat : ℤ) = b - b₀ :=
      Int.toNat_of_nonneg (Int.sub_nonneg.mpr (hle b hb))
    have hpow : (t : KF) ^ (b - b₀).toNat = (t : KF) ^ (-b₀) * (t : KF) ^ b := by
      rw [← zpow_natCast, hcast, zpow_sub₀ ht, zpow_neg, div_eq_mul_inv]
      ring
    rw [hpow]
    ring
  · rintro ⟨v₀, h1, h0⟩
    refine ⟨v₀, ?_⟩
    show (∑ b ∈ s, Polynomial.C (ℓ b v₀) * Polynomial.X ^ (b - b₀).toNat) = 1
    rw [Finset.sum_eq_single b₀]
    · simp [h1]
    · intro b hb hbne
      simp [h0 b hb hbne]
    · intro hnot
      exact absurd hb₀ hnot

end HodgeAtoms
