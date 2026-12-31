module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.NonnegativeZCoefficientSubring
public import TauCeti.Algebra.Category.ModuleCat.Tower.Basic
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module_public.LoopStage

@[expose] public noncomputable section

open CategoryTheory Opposite
open scoped TensorProduct DirectSum

namespace HodgeAtoms.QRR

variable {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J]
  (degΓ : Γ →+ ℤ) (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
  (H : Type) [AddCommGroup H] [Module ℂ H]
  (V : ℕ → Type) [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]








/-- The part of the stage of the loop module without negative powers of `z`. -/
def loopStagePositive (n : ℕ) : Submodule ℂ (LoopStage ω degx pos H n) :=
  Submodule.span ℂ {t | ∃ (φ : H) (f : LaurentSeries (Stage ω degx pos n)),
    f ∈ Nodes.Concepts.nonnegativeZCoefficientSubring (Stage ω degx pos n) ∧ t = f ⊗ₜ[ℂ] φ}















end HodgeAtoms.QRR
