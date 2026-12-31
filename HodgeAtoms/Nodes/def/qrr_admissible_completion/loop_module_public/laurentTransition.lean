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


/-- The coefficientwise map on Laurent series of the transition map of stages. -/
def laurentTransition (n : ℕ) :
    LaurentSeries (Stage ω degx pos (n + 1)) →ₗ[ℂ] LaurentSeries (Stage ω degx pos n) where
  toFun f := f.map (stageTransition ω degx pos n)
  map_add' f g := by ext k; simp
  map_smul' c f := by ext k; simp





















end HodgeAtoms.QRR
