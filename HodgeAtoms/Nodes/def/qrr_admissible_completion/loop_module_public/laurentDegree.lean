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





/-- The degree-`v` part of the Laurent series over the stage, with `z` of degree `2`: the
coefficient of `z^k` has degree `v - 2k`. -/
def laurentDegree (n : ℕ) (v : ℤ) : Submodule ℂ (LaurentSeries (Stage ω degx pos n)) where
  carrier := {f | ∀ k : ℤ, f.coeff k ∈ TauCeti.GradedAlgebra.quotientPiece
    (polyGrading degΓ degx).piece (filtration ω degx pos n) (v - 2 * k)}
  zero_mem' := fun k => by
    rw [HahnSeries.coeff_zero]
    exact Submodule.zero_mem _
  add_mem' := fun ha hb k => by
    rw [HahnSeries.coeff_add]
    exact Submodule.add_mem _ (ha k) (hb k)
  smul_mem' := fun c f hf k => by
    rw [HahnSeries.coeff_smul]
    exact Submodule.smul_mem _ c (hf k)


















end HodgeAtoms.QRR
