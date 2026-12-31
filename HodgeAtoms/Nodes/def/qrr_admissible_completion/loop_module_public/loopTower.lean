module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Tower.Basic
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module_public.loopTransition

@[expose] public noncomputable section

open CategoryTheory Opposite
open scoped TensorProduct DirectSum

namespace HodgeAtoms.QRR

variable {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J]
  (degΓ : Γ →+ ℤ) (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
  (H : Type) [AddCommGroup H] [Module ℂ H]
  (V : ℕ → Type) [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]









/-- The tower of the stages of the loop module. -/
def loopTower : TauCeti.ModuleTower.{0} ℂ :=
  Functor.ofOpSequence (X := fun n => ModuleCat.of ℂ (LoopStage ω degx pos H n))
    fun n => ModuleCat.ofHom (loopTransition ω degx pos H n)














end HodgeAtoms.QRR
