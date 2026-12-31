module

public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.window
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_public.qrrStageOperator
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_public.qrrStageOperator.api
import Mathlib.Tactic

public section
namespace HodgeAtoms.QRR

/-- A finite triangular window of input coordinates determines a stage
operator coordinate. The Taylor sum stops at L even at a much higher stage. -/
theorem qrrStageOperator_window {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J]
    (ω : Γ → ℝ) (w : J → ℤ) (pos : J → ℕ)
    {H : Type} [Ring H] [Algebra ℂ H] {I : Type} [Fintype I] (φ : Module.Basis I ℂ H)
    {ι : Type} [Fintype ι] (weight : ι → ℤ) (ch : ι → ℕ → H) (hw : ∀ α, weight α ≠ 0)
    (n L : ℕ) (hL : L ≤ n) (p : ℤ) (b : I)
    (A : ℕ → Stage ω w pos n →ₗ[ℂ] ℂ)
    (hA : ∀ k ≤ L, ∀ e x, A k (stageLambda ω w pos n e * x) =
      if e ≤ k then A (k-e) x else 0)
    (x : LoopStage ω w pos H n) (y : ℕ → ℕ → ℤ → H)
    (hy : ∀ k ≤ L, ∀ q : ℤ, p - (L - k : ℤ) ≤ q → q ≤ p + (L - k : ℤ) → ∀ i,
      A k (loopCoord ω w pos φ n q i x) = φ.repr (y 0 k q) i)
    (hs : ∀ r k q, y (r+1) k q =
      ∑ e ∈ Finset.range (k+1), ∑ α, ∑ lm ∈ Finset.HasAntidiagonal.antidiagonal (e+1),
        qrrCoefficient (weight α) e lm.2 •
          (ch α lm.1 * y r (k-e) (q - ((lm.2 : ℤ) - 1)))) :
    A L (loopCoord ω w pos φ n p b (qrrStageOperator ω w pos H weight ch hw n x)) =
      φ.repr (∑ r ∈ Finset.range (L+1), (r.factorial : ℂ)⁻¹ • y r L p) b := by
  let T : Module.End ℂ (LoopStage ω w pos H n) :=
    Algebra.lmul ℂ _ (qrrExponent ω w pos H weight ch n)
  have hp (r : ℕ) : ∀ k ≤ L, ∀ q : ℤ, p - (L - k : ℤ) ≤ q → q ≤ p + (L - k : ℤ) → ∀ i,
      A k (loopCoord ω w pos φ n q i ((T ^ r) x)) = φ.repr (y r k q) i := by
    induction r with
    | zero => simpa using hy
    | succ r ih =>
      intro k hk q hq hq' i
      rw [pow_succ', mul_apply_eq_comp, hs]
      refine qrrExponent_window ω w pos φ weight ch n k (hk.trans hL) q i A
        (hA k hk) ((T ^ r) x) (y r) ?_
      intro j hj u hu hu' a
      exact ih j (by omega) u (by omega) (by omega) a
  have hz (r : ℕ) : ∀ k < r, ∀ q, y r k q = 0 := by
    induction r with
    | zero => intro k hk; omega
    | succ r ih =>
      intro k hk q
      rw [hs]
      refine Finset.sum_eq_zero fun e hem => Finset.sum_eq_zero fun α _ =>
        Finset.sum_eq_zero fun lm _ => ?_
      have := Finset.mem_range.mp hem
      by_cases he : e = 0
      · simp [he, qrrCoefficient, twistParameter]
      rw [ih (k-e) (by omega), mul_zero, smul_zero]
  rw [qrrStageOperator_eq_sum, LinearMap.sum_apply, map_sum, map_sum, map_sum,
    Finsupp.finsetSum_apply]
  refine Eq.trans (Finset.sum_congr rfl (g := fun r =>
    φ.repr ((r.factorial : ℂ)⁻¹ • y r L p) b) ?_) ?_
  · intro r _
    rw [LinearMap.smul_apply, map_smul, map_smul, map_smul, Finsupp.smul_apply]
    exact congrArg ((r.factorial : ℂ)⁻¹ • ·) (hp r L le_rfl p (by omega) (by omega) b)
  symm
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hL)) ?_
  intro r _ hr
  simp only [Finset.mem_range] at hr
  simp [hz r L (by omega)]

end HodgeAtoms.QRR
