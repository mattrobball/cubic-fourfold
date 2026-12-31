module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Tower.Basic
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module_public.loop_smul_mem

@[expose] public noncomputable section

open CategoryTheory Opposite
open scoped TensorProduct DirectSum

namespace HodgeAtoms.QRR

variable {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J]
  (degΓ : Γ →+ ℤ) (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
  (H : Type) [AddCommGroup H] [Module ℂ H]
  (V : ℕ → Type) [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]



















/-- The loop module `⨁_w lim_N (H ⊗_ℂ (P / I_N)((z)))_w`, realised as the sum of its homogeneous
parts inside the product of the stages. -/
def loop : Submodule (coefficientRing degΓ ω degx pos)
    (∀ n, LoopStage ω degx pos (⨁ i, V i) n) where
  carrier := {h | h ∈ ⨆ w, loopDegree degΓ ω degx pos V w}
  zero_mem' := Submodule.zero_mem _
  add_mem' := fun ha hb => Submodule.add_mem _ ha hb
  smul_mem' := fun a h hh => loop_smul_mem degΓ ω degx pos V a h hh

/-- The additive group structure of the loop module. -/
instance loopAddCommGroup : AddCommGroup (loop degΓ ω degx pos V) :=
  Module.addCommMonoidToAddCommGroup (coefficientRing degΓ ω degx pos)



end HodgeAtoms.QRR
