module

public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.loop_operator_public.qrrOperator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.exponent.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.definitions.api
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_public.qrrStageOperator.api
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_private.helpers_2
import Mathlib.RingTheory.Nilpotent.Exp

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct

namespace HodgeAtoms.QRR

theorem exp_sum_mul_neg {A : Type*} [Ring A] [Algebra ℂ A] {a : A} {k : ℕ} (h : a ^ k = 0) :
    (∑ j ∈ Finset.range k, ((j.factorial : ℂ)⁻¹) • a ^ j) *
      (∑ j ∈ Finset.range k, ((j.factorial : ℂ)⁻¹) • (-a) ^ j) = 1 := by
  letI : Algebra ℚ A := Algebra.compHom A (algebraMap ℚ ℂ)
  have h' : (-a) ^ k = 0 := by rw [neg_pow, h, mul_zero]
  have e : ∀ b : A, b ^ k = 0 → ∑ j ∈ Finset.range k, ((j.factorial : ℂ)⁻¹) • b ^ j =
      IsNilpotent.exp b := fun b hb => by
    rw [IsNilpotent.exp_eq_sum hb]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Rat.cast_smul_eq_qsmul ℂ]
    push_cast
    rfl
  rw [e a h, e _ h', IsNilpotent.exp_mul_exp_neg_self ⟨k, h⟩]

section Stage

variable {Γ J : Type} [AddCommMonoid Γ] (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
  (H : Type) [Ring H] [Algebra ℂ H] {ι : Type} [Fintype ι] (weight : ι → ℤ) (ch : ι → ℕ → H)
  (hweight : ∀ α, weight α ≠ 0) (n : ℕ)

noncomputable local instance : AddCommGroup (LoopStage ω degx pos H n) :=
  TensorProduct.addCommGroup
noncomputable local instance : Module ℂ (LoopStage ω degx pos H n) := TensorProduct.instModule
noncomputable local instance : Ring (Module.End ℂ (LoopStage ω degx pos H n)) :=
  @Module.End.instRing ℂ (LoopStage ω degx pos H n) _ _ _


/-- The operator of the opposite classes, as a sum over the powers of the exponent. -/
theorem qrrStageOperator_neg_apply (x : LoopStage ω degx pos H n) :
    qrrStageOperator ω degx pos H weight (fun α l => -ch α l) hweight n x =
      ∑ r ∈ Finset.range (n + 1), ((-1) ^ r * (r.factorial : ℂ)⁻¹) •
        ((Algebra.lmul ℂ (LoopStage ω degx pos H n) (qrrExponent ω degx pos H weight ch n) :
          Module.End ℂ (LoopStage ω degx pos H n)) ^ r) x := by
  have hneg : ∀ a : LoopStage ω degx pos H n,
      (Algebra.lmul ℂ (LoopStage ω degx pos H n)) (-a) =
        -((Algebra.lmul ℂ (LoopStage ω degx pos H n)) a) :=
    fun a => map_neg (Algebra.lmul ℂ (LoopStage ω degx pos H n)) a
  rw [qrrStageOperator_eq_sum, qrrExponent_neg, hneg, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← neg_one_smul ℂ, smul_pow, smul_smul, LinearMap.smul_apply, mul_comm]

/-- The operator of the opposite classes is the inverse. -/
theorem qrrStageOperator_apply_neg (x : LoopStage ω degx pos H n) :
    qrrStageOperator ω degx pos H weight ch hweight n
      (qrrStageOperator ω degx pos H weight (fun α l => -ch α l) hweight n x) = x := by
  have hpow : ∀ (m : ℕ) (x : Module.End ℂ (LoopStage ω degx pos H n)),
      @HPow.hPow _ ℕ _ (@instHPow _ ℕ (@NPow.toPow _ (@Monoid.toNPow _ Ring.toSemiring.toMonoid)))
          x m =
        @HPow.hPow _ ℕ _ (@instHPow _ ℕ (@NPow.toPow _ (@Monoid.toNPow _ Module.End.instMonoid)))
          x m := by
    intro m x
    induction m with
    | zero => simp only [pow_zero]
    | succ m _ih => simp only [pow_succ]
  have h := exp_sum_mul_neg
    (a := (Algebra.lmul ℂ (LoopStage ω degx pos H n)) (qrrExponent ω degx pos H weight ch n))
    (k := n + 1) (by rw [hpow]; exact lmul_qrrExponent_pow_eq_zero ω degx pos H weight ch n)
  have hneg2 : ∀ a : LoopStage ω degx pos H n,
      -((Algebra.lmul ℂ (LoopStage ω degx pos H n)) a) =
        (Algebra.lmul ℂ (LoopStage ω degx pos H n)) (-a) :=
    fun a => (map_neg (Algebra.lmul ℂ (LoopStage ω degx pos H n)) a).symm
  rw [hneg2, ← qrrExponent_neg] at h
  rw [qrrStageOperator_eq_sum, qrrStageOperator_eq_sum]
  exact congrArg (fun f : Module.End ℂ (LoopStage ω degx pos H n) => f x) h

theorem qrrStageOperator_neg_apply_self (x : LoopStage ω degx pos H n) :
    qrrStageOperator ω degx pos H weight (fun α l => -ch α l) hweight n
      (qrrStageOperator ω degx pos H weight ch hweight n x) = x := by
  have h := qrrStageOperator_apply_neg ω degx pos H weight (fun α l => -ch α l) hweight n x
  simp only [neg_neg] at h
  exact h

end Stage

variable (F : SmoothProjectiveComplexVariety) {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J]
  (degΓ : Γ →+ ℤ) (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
  {ι : Type} [Fintype ι] (weight : ι → ℤ) (ch : ι → ℕ → CohomologyRing F)
  (hweight : ∀ α, weight α ≠ 0)
  (hch : ∀ α l, ch α l ∈ DirectSum.summand ℂ (cohomologyPart F) (2 * l))

/-- The operator on the loop module is invertible. -/
theorem qrrOperator_bijective :
    Function.Bijective (qrrOperator F degΓ ω degx pos weight ch hweight hch) := by
  constructor
  · intro g h hgh
    refine Subtype.ext (funext fun n => ?_)
    have h1 := congrArg (fun f : loop degΓ ω degx pos (cohomologyPart F) => f.1 n) hgh
    simp only [qrrOperator_apply_val] at h1
    rw [← qrrStageOperator_neg_apply_self ω degx pos (CohomologyRing F) weight ch hweight n (g.1 n),
      h1, qrrStageOperator_neg_apply_self]
  · intro h
    refine ⟨qrrOperator F degΓ ω degx pos weight (fun α l => -ch α l) hweight
      (fun α l => Submodule.neg_mem _ (hch α l)) h, Subtype.ext (funext fun n => ?_)⟩
    rw [qrrOperator_apply_val, qrrOperator_apply_val]
    exact qrrStageOperator_apply_neg ω degx pos (CohomologyRing F) weight ch hweight n (h.1 n)

end HodgeAtoms.QRR
