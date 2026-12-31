module

public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_public.qrrExponent
import all HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_public.qrrExponent
import all HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_public.qrrTerm
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_public.stageLambda

public section

open scoped TensorProduct

namespace HodgeAtoms.QRR

/-- The exponent of the operator is linear in the characteristic classes. -/
theorem qrrExponent_neg {Γ J : Type} [AddCommMonoid Γ] (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
    (H : Type) [Ring H] [Algebra ℂ H] {ι : Type} [Fintype ι] (weight : ι → ℤ) (ch : ι → ℕ → H)
    (n : ℕ) : qrrExponent ω degx pos H weight (fun α l => -ch α l) n =
      -qrrExponent ω degx pos H weight ch n := by
  have hterm : ∀ (k : ℕ) (α : ι) (lm : ℕ × ℕ),
      qrrCoefficient (weight α) k lm.2 •
          ((HahnSeries.single ((lm.2 : ℤ) - 1) (stageLambda ω degx pos n k) :
            LaurentSeries (Stage ω degx pos n)) ⊗ₜ[ℂ] (-ch α lm.1)) =
        -(qrrCoefficient (weight α) k lm.2 •
          ((HahnSeries.single ((lm.2 : ℤ) - 1) (stageLambda ω degx pos n k) :
            LaurentSeries (Stage ω degx pos n)) ⊗ₜ[ℂ] ch α lm.1)) := by
    intro k α lm
    rw [TensorProduct.tmul_neg]
    exact @smul_neg ℂ (LoopStage ω degx pos H n) _ _ _ _
  simp only [qrrExponent, qrrTerm]
  rw [Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun α _ =>
    Finset.sum_congr rfl fun lm _ => hterm k α lm]
  exact (Finset.sum_congr rfl fun k _ => (Finset.sum_congr rfl fun α _ =>
    @Finset.sum_neg_distrib _ (LoopStage ω degx pos H n) _ _ _).trans
      (@Finset.sum_neg_distrib _ (LoopStage ω degx pos H n) _ _ _)).trans
    (@Finset.sum_neg_distrib _ (LoopStage ω degx pos H n) _ _ _)

end HodgeAtoms.QRR
