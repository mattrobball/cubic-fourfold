module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Tower.Basic
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module_public.loopDegree
import all HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module_public.loopDegree

@[expose] public noncomputable section

open CategoryTheory Opposite
open scoped TensorProduct DirectSum

namespace HodgeAtoms.QRR

variable {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J]
  (degΓ : Γ →+ ℤ) (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
  (H : Type) [AddCommGroup H] [Module ℂ H]
  (V : ℕ → Type) [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]













theorem mem_loopDegree_iff (w : ℤ) (h : ∀ n, LoopStage ω degx pos (⨁ i, V i) n) :
    h ∈ loopDegree degΓ ω degx pos V w ↔
      (∀ n, loopTransition ω degx pos (⨁ i, V i) n (h (n + 1)) = h n) ∧
        ∀ n, h n ∈ loopStageDegree degΓ ω degx pos V n w := by
  rw [loopDegree, Submodule.mem_inf, mem_loopLimit_iff, Submodule.mem_pi]
  simp










end HodgeAtoms.QRR
