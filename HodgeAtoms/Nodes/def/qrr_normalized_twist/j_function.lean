module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.stage_correlator
public import Mathlib.Algebra.BigOperators.Finprod
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_public.stageLambda

public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.QRR

variable {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J] (degΓ : Γ →+ ℤ)
  (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
  {H : Type} [Ring H] [Algebra ℂ H] {I : Type} [Fintype I]

/-- The coefficient of `z^k` of an element of a stage of the loop module. -/
def loopCoeff (n : ℕ) (k : ℤ) :
    LoopStage ω degx pos H n →ₗ[ℂ] Stage ω degx pos n ⊗[ℂ] H :=
  LinearMap.rTensor H (HahnSeries.coeff.linearMap k)

/-- The term of the twisted J-function at `m` insertions of `t`, the class `d`, the `ψ`-powers `k` of
these insertions, and the basis vector `i` and `ψ`-power `k₀` of the last insertion, on the stage
`P / I_(n+1)`. Here `c j` is the coefficient of `λ⁻ʲ` of `c(V)⁻¹`. The coefficient is written to the
left of the class `φ^i / c(V)`, with the Koszul sign. -/
def jTerm (corr : ∀ m : ℕ, Γ → (Fin m → H) → (Fin m → ℕ) → Polynomial ℂ)
    (φ : Module.Basis I ℂ H) (deg : I → ℕ) (φdual : I → H) (N : ℕ) (c : ℕ → H)
    (n : ℕ) (t : LoopStage ω degx pos H n)
    (a : Σ m : ℕ, Γ × (Fin m → ℕ) × I × ℕ) : LoopStage ω degx pos H n :=
  let m := a.1
  let d := a.2.1
  let k := a.2.2.1
  let i := a.2.2.2.1
  let k₀ := a.2.2.2.2
  let g : Stage ω degx pos n :=
    (((m.factorial : ℂ)⁻¹ * (-1) ^ (∑ j, k j)) •
      Ideal.Quotient.mk (filtration ω degx pos n) (polyMonomial Γ degx 0 d)) *
      stageCorrelator degΓ ω degx pos corr φ deg n d
        (Fin.snoc (α := fun _ => Stage ω degx pos n ⊗[ℂ] H)
          (fun j => loopCoeff ω degx pos n (k j : ℤ) t) (1 ⊗ₜ[ℂ] φ i))
        (Fin.snoc (α := fun _ => ℕ) k k₀)
  ∑ j ∈ Finset.range (N + 1),
    (HahnSeries.single (-(k₀ : ℤ) - 1) (stageLambda ω degx pos n j *
      stageTwist degΓ ω degx pos (deg i : ℤ) n g) :
        LaurentSeries (Stage ω degx pos n)) ⊗ₜ[ℂ] (c j * φdual i)



end HodgeAtoms.QRR
