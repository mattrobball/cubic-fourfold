module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Tower.Basic
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.coefficient_ring_public.poly_algebraMap_mem.api
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module_public.laurentTransition
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module_public.loopTransition
import all HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module_public.laurentTransition

@[expose] public noncomputable section

open CategoryTheory Opposite
open scoped TensorProduct DirectSum

namespace HodgeAtoms.QRR

variable {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J]
  (degΓ : Γ →+ ℤ) (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
  (H : Type) [AddCommGroup H] [Module ℂ H]
  (V : ℕ → Type) [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]















theorem loopTransition_smul (n : ℕ) (a : coefficientRing degΓ ω degx pos)
    (t : LoopStage ω degx pos H (n + 1)) :
    loopTransition ω degx pos H n (a • t) = a • loopTransition ω degx pos H n t := by
  induction t using TensorProduct.induction_on with
  | zero => rw [smul_zero, map_zero, smul_zero]
  | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]
  | tmul f φ =>
    rw [loopStage_smul_tmul]
    simp only [loopTransition, TensorProduct.map_tmul]
    rw [loopStage_smul_tmul]
    congr 1
    ext k
    simp [laurentTransition, stageTransition_projection]








end HodgeAtoms.QRR
