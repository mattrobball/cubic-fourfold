module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.loop_coordinates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.numeric_matrix
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_public.qrrExponent
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_public.qrrCoefficient
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_public.qrrTerm.api
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_private.helpers_2
import Mathlib.Tactic

public section

namespace HodgeAtoms.QRR

/-- Project one application of the QRR exponent in inverse degree L.
Only input modes within distance L of the output mode are needed. -/
theorem qrrExponent_window {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J]
    (ω : Γ → ℝ) (w : J → ℤ) (pos : J → ℕ)
    {H : Type} [Ring H] [Algebra ℂ H] {I : Type} [Fintype I] (φ : Module.Basis I ℂ H)
    {ι : Type} [Fintype ι] (weight : ι → ℤ) (ch : ι → ℕ → H)
    (n L : ℕ) (hL : L ≤ n) (p : ℤ) (b : I)
    (A : ℕ → Stage ω w pos n →ₗ[ℂ] ℂ)
    (hA : ∀ e x, A L (stageLambda ω w pos n e * x) =
      if e ≤ L then A (L-e) x else 0)
    (x : LoopStage ω w pos H n) (y : ℕ → ℤ → H)
    (hy : ∀ k < L, ∀ q : ℤ, p - (L - k : ℤ) ≤ q → q ≤ p + (L - k : ℤ) → ∀ i,
      A k (loopCoord ω w pos φ n q i x) = φ.repr (y k q) i) :
    A L (loopCoord ω w pos φ n p b
      (Algebra.lmul ℂ (LoopStage ω w pos H n) (qrrExponent ω w pos H weight ch n) x)) =
    φ.repr (∑ e ∈ Finset.range (L+1), ∑ α, ∑ lm ∈ Finset.HasAntidiagonal.antidiagonal (e+1),
      qrrCoefficient (weight α) e lm.2 •
        (ch α lm.1 * y (L-e) (p - ((lm.2 : ℤ) - 1)))) b := by
  classical
  have step (e : ℕ) (u : H) (q : ℤ) :
      A L (loopCoord ω w pos φ n p b (loopStageMul ω w pos H n e q u x)) =
      ∑ i, φ.repr (u * φ i) b * (if e ≤ L then
        A (L-e) (loopCoord ω w pos φ n (p-q) i x) else 0) := by
    rw [loopCoord_loopStageMul, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc, map_smul, hA, smul_eq_mul]
  rw [lmul_qrrExponent, LinearMap.sum_apply, map_sum, map_sum]
  simp only [lmul_qrrTerm, LinearMap.sum_apply, map_sum, LinearMap.smul_apply,
    map_smul, step, Finsupp.finsetSum_apply, Finsupp.smul_apply]
  refine Eq.trans (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hL)) ?_).symm ?_
  · intro e _ he
    have h : ¬e ≤ L := by simp only [Finset.mem_range] at he; omega
    simp [h]
  refine Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun α _ =>
    Finset.sum_congr rfl fun lm hlm => ?_
  have he' : e ≤ L := Nat.le_of_lt_succ (Finset.mem_range.mp he)
  have hm := Finset.HasAntidiagonal.mem_antidiagonal.mp hlm
  by_cases hz : e = 0
  · subst e
    simp [qrrCoefficient, twistParameter]
  simp only [ite_eq_left he', hy (L-e) (by omega) (p - ((lm.2 : ℤ) - 1)) (by omega) (by omega)]
  congr 1
  conv_rhs => rw [← φ.sum_repr (y (L-e) (p - ((lm.2 : ℤ) - 1)))]
  rw [Finset.mul_sum, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

end HodgeAtoms.QRR
