module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.RingTheory.Nilpotent.Exp
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_public.qrrTerm

@[expose] public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.QRR

variable {Γ J : Type} [AddCommMonoid Γ] (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
  (H : Type) [Ring H] [Algebra ℂ H]
  {ι : Type} [Fintype ι] (weight : ι → ℤ) (ch : ι → ℕ → H)













/-- The exponent of the QRR operator on the stage `P / I_(n+1)`, where `λ⁻ᵏ = 0` for `k > n`: the sum
over `α` and over `l, m ≥ 0` with `l + m - 1 = k ≤ n` of `s_k ch_l(V_α) (B_m / m!) (-z)^(m-1)`, an
element of the stage of the loop module. -/
def qrrExponent (n : ℕ) : LoopStage ω degx pos H n :=
  ∑ k ∈ Finset.range (n + 1), qrrTerm ω degx pos H weight ch n k k























end HodgeAtoms.QRR
