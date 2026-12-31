module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Tower.Basic
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module_public.loop
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module_public.loopStagePositive_smul

public noncomputable section

open CategoryTheory Opposite
open scoped TensorProduct DirectSum

namespace HodgeAtoms.QRR

variable {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J]
  (degΓ : Γ →+ ℤ) (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
  (H : Type) [AddCommGroup H] [Module ℂ H]
  (V : ℕ → Type) [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]





















/-- The positive part of the loop module: no negative powers of `z` at any stage. -/
def loopPositive : Submodule (coefficientRing degΓ ω degx pos) (loop degΓ ω degx pos V) where
  carrier := {h | ∀ n, h.1 n ∈ loopStagePositive ω degx pos (⨁ i, V i) n}
  zero_mem' := fun _ => Submodule.zero_mem _
  add_mem' := fun ha hb n => Submodule.add_mem _ (ha n) (hb n)
  smul_mem' := fun a _ hh n => loopStagePositive_smul degΓ ω degx pos (⨁ i, V i) n a _ (hh n)


end HodgeAtoms.QRR
