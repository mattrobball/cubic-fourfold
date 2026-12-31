module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Complex.Basic
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic

public section

namespace HodgeAtoms

open scoped Classical

/-- Below a bound, the coefficients of a family are determined step by step. -/
private theorem eq_zero_of_step {A : Type*} [Zero A] (u : ℤ → A) (B K : ℤ)
    (hB : ∀ l < B, u l = 0) (hstep : ∀ l < K, (∀ l' < l, u l' = 0) → u l = 0) :
    ∀ l < K, u l = 0 := by
  have key : ∀ N : ℕ, ∀ l < B + N, l < K → u l = 0 := by
    intro N
    induction N with
    | zero => intro l hl _; exact hB l (by simpa using hl)
    | succ N ih =>
      intro l hl hlK
      by_cases h : l < B + N
      · exact ih l h hlK
      · refine hstep l hlK fun l' hl' => ih l' ?_ (hl'.trans hlK)
        push_cast at hl
        omega
  intro l hl
  exact key (l - B + 1).toNat l (by omega) hl

/-- Let `out` be the family `κ • u` with its integer exponents `l` moved to `stride * l + amp`. If
`out` is bounded below at `z₀`, and the values `c` agree with `u` at the lowest exponent of `u` and
start with `μ • φ` in order `-n`, then `out` has, below one step above `amp - stride * n`, the single
coefficient `(κ * μ) • φ` at that exponent. -/
@[blueprint "fourier_coefficient_reindex_lowest_term"]
theorem fourierCoefficientReindex_lowest_term {L M A : Type*} [Ring A] [Algebra ℂ A]
    (z₀ : L) (m : M) (u out : L × ℤ → M → Polynomial A) (κ μ : ℂ) (hκ : κ ≠ 0)
    (stride amp : ℤ) (hst : 0 < stride)
    (hRe : FourierCoefficientReindex (fun l : L × ℤ => (l.1, stride * l.2 + amp))
      (fun l m => κ • u l m) out)
    (B : ℤ) (hB : ∀ k < B, out (z₀, k) m = 0) (c : ℤ → ℤ → A) (φ : A) (n : ℕ)
    (hlow : ∀ K : ℤ, (∀ k < K, u (z₀, k) m = 0) → ∀ p : ℕ, c K p = (u (z₀, K) m).coeff p)
    (hc : ∀ k ≤ -(n : ℤ), ∀ z : ℤ, c k z = if k = -(n : ℤ) ∧ z = 0 then μ • φ else 0)
    (k : ℤ) (hk : k < amp - stride * n + stride) :
    out (z₀, k) m = if k = amp - stride * n then Polynomial.C ((κ * μ) • φ) else 0 := by
  have hinj : Function.Injective fun l : L × ℤ => (l.1, stride * l.2 + amp) := by
    intro l l' hl
    have h1 := congrArg Prod.fst hl
    have h2 := congrArg Prod.snd hl
    dsimp only at h1 h2
    exact Prod.ext h1 (mul_left_cancel₀ hst.ne' (add_right_cancel h2))
  have hval := fourierCoefficientReindex_apply_of_injective hRe hinj
  have hzero : ∀ l < -(n : ℤ), u (z₀, l) m = 0 := by
    refine eq_zero_of_step (fun l => u (z₀, l) m) (min 0 (B - amp)) _ (fun l hl => ?_)
      fun l hl ih => ?_
    · have h1 : l < 0 := hl.trans_le (min_le_left _ _)
      have h2 : l < B - amp := hl.trans_le (min_le_right _ _)
      have h3 : stride * l ≤ l := by nlinarith
      exact (smul_eq_zero_iff_right hκ).mp
        ((hval (z₀, l) m).symm.trans (hB (stride * l + amp) (by omega)))
    · refine Polynomial.ext fun p => ?_
      rw [← hlow l ih p, hc l hl.le p, ite_eq_right fun h => hl.ne h.1, Polynomial.coeff_zero]
  have hlead : u (z₀, -(n : ℤ)) m = Polynomial.C (μ • φ) := by
    refine Polynomial.ext fun p => ?_
    rw [← hlow _ hzero p, hc _ le_rfl p, Polynomial.coeff_C]
    simp only [true_and, Nat.cast_eq_zero]
  by_cases hex : ∃ l : ℤ, stride * l + amp = k
  · obtain ⟨l, rfl⟩ := hex
    refine (hval (z₀, l) m).trans ?_
    have hln : l ≤ -(n : ℤ) := by
      by_contra hc
      have h1 : -(n : ℤ) + 1 ≤ l := by omega
      have h2 := mul_le_mul_of_nonneg_left h1 hst.le
      rw [mul_add, mul_neg, mul_one] at h2
      omega
    rcases hln.lt_or_eq with hlt | rfl
    · rw [hzero l hlt, smul_zero, ite_eq_right]
      intro h1
      have h2 : stride * l = stride * -(n : ℤ) := by rw [mul_neg]; omega
      exact hlt.ne (mul_left_cancel₀ hst.ne' h2)
    · rw [hlead, ite_eq_left (by rw [mul_neg]; ring), Polynomial.smul_C, smul_smul]
  · rw [ite_eq_right fun h1 => hex ⟨-(n : ℤ), by rw [h1, mul_neg]; ring⟩]
    exact fourierCoefficientReindex_eq_zero hRe (z₀, k) m fun l hl =>
      absurd ⟨l.2, congrArg Prod.snd hl⟩ hex

end HodgeAtoms
