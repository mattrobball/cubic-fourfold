module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.BigOperators.Finprod
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_function
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_function_public.JIndex

public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.QRR

variable {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J] (degΓ : Γ →+ ℤ)
  (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
  {H : Type} [Ring H] [Algebra ℂ H] {I : Type} [Fintype I]




/-- The twisted J-function at an input `t`, on the stage `P / I_(n+1)`:
`z + t(z) + ∑ (Q^d / m!) (φ^i / c(V)) ⟨t(-ψ), …, t(-ψ), φ_i / (z - ψ)⟩`. -/
def jStage (corr : ∀ m : ℕ, Γ → (Fin m → H) → (Fin m → ℕ) → Polynomial ℂ)
    (φ : Module.Basis I ℂ H) (deg : I → ℕ) (φdual : I → H) (N : ℕ) (c : ℕ → H)
    (n : ℕ) (t : LoopStage ω degx pos H n) : LoopStage ω degx pos H n :=
  (HahnSeries.single 1 1 : LaurentSeries (Stage ω degx pos n)) ⊗ₜ[ℂ] (1 : H) + t +
    ∑ᶠ a ∈ JIndex Γ I, jTerm degΓ ω degx pos corr φ deg φdual N c n t a

end HodgeAtoms.QRR
