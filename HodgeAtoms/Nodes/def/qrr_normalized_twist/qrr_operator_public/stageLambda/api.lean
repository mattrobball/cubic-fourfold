module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.RingTheory.Nilpotent.Exp
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_filtration_private.helpers_1
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_private.helpers_0
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_public.stageLambda
import all HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_public.stageLambda

@[expose] public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.QRR

variable {Γ J : Type} [AddCommMonoid Γ] (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
  (H : Type) [Ring H] [Algebra ℂ H]
  {ι : Type} [Fintype ι] (weight : ι → ℤ) (ch : ι → ℕ → H)




theorem stageLambda_comm (n k : ℕ) (s : Stage (Γ := Γ) ω degx pos n) :
    stageLambda ω degx pos n k * s = s * stageLambda ω degx pos n k := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective s
  rw [stageLambda, ← map_mul, ← map_mul, polyMonomial_comm]

theorem stageLambda_mul (n j k : ℕ) :
    stageLambda (Γ := Γ) ω degx pos n j * stageLambda ω degx pos n k =
      stageLambda ω degx pos n (j + k) := by
  rw [stageLambda, stageLambda, ← map_mul, polyMonomial_mul, add_zero, stageLambda]































end HodgeAtoms.QRR
