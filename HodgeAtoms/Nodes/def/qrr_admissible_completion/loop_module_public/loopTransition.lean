module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Tower.Basic
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module_public.LoopStage
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module_public.laurentTransition

@[expose] public noncomputable section

open CategoryTheory Opposite
open scoped TensorProduct DirectSum

namespace HodgeAtoms.QRR

variable {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J]
  (degΓ : Γ →+ ℤ) (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
  (H : Type) [AddCommGroup H] [Module ℂ H]
  (V : ℕ → Type) [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]



/-- The transition map of the stages of the loop module. -/
def loopTransition (n : ℕ) : LoopStage ω degx pos H (n + 1) →ₗ[ℂ] LoopStage ω degx pos H n :=
  TensorProduct.map (laurentTransition ω degx pos n) LinearMap.id




















end HodgeAtoms.QRR
