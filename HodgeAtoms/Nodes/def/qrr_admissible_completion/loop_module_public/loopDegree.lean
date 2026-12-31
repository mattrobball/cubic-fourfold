module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Tower.Basic
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module_public.loopLimit
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module_public.loopStageDegree

public noncomputable section

open CategoryTheory Opposite
open scoped TensorProduct DirectSum

namespace HodgeAtoms.QRR

variable {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J]
  (degΓ : Γ →+ ℤ) (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
  (H : Type) [AddCommGroup H] [Module ℂ H]
  (V : ℕ → Type) [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]












/-- The degree-`w` part of the loop module: the elements of the inverse limit of the stages whose
components all have degree `w`. -/
def loopDegree (w : ℤ) : Submodule ℂ (∀ n, LoopStage ω degx pos (⨁ i, V i) n) :=
  loopLimit ω degx pos (⨁ i, V i) ⊓
    Submodule.pi Set.univ fun n => loopStageDegree degΓ ω degx pos V n w











end HodgeAtoms.QRR
