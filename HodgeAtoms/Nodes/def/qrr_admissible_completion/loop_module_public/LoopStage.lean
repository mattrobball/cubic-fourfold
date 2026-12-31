module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Tower.Basic
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.coefficient_ring_public.poly_algebraMap_mem
public import Mathlib.RingTheory.LaurentSeries

@[expose] public noncomputable section

open CategoryTheory Opposite
open scoped TensorProduct DirectSum

namespace HodgeAtoms.QRR

variable {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J]
  (degΓ : Γ →+ ℤ) (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
  (H : Type) [AddCommGroup H] [Module ℂ H]
  (V : ℕ → Type) [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]

/-- The stage of the loop module: `H ⊗_ℂ (P / I_(n+1))((z))`, written as the base change
`(P / I_(n+1))((z)) ⊗_ℂ H` with coefficients on the left. -/
abbrev LoopStage (n : ℕ) : Type := LaurentSeries (Stage ω degx pos n) ⊗[ℂ] H



/-- The coefficient ring acts on the stage of the loop module through its stage. -/
instance loopStageModule (n : ℕ) :
    Module (coefficientRing degΓ ω degx pos) (LoopStage ω degx pos H n) :=
  Module.compHom _ (stageProjection degΓ ω degx pos n).toRingHom



















end HodgeAtoms.QRR
