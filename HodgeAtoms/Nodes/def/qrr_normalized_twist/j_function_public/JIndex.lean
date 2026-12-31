module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.BigOperators.Finprod
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_filtration_public.filtration
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.IsConnected
public import Mathlib.Data.Fintype.Order
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import Mathlib.Topology.Spectral.Prespectral

public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.QRR

variable {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J] (degΓ : Γ →+ ℤ)
  (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
  {H : Type} [Ring H] [Algebra ℂ H] {I : Type} [Fintype I]



/-- The index set of the terms of the J-function: `(m, d)` is neither `(0, 0)` nor `(1, 0)`. -/
def JIndex (Γ I : Type) [AddCommMonoid Γ] : Set (Σ m : ℕ, Γ × (Fin m → ℕ) × I × ℕ) :=
  {a | ¬ (a.1 = 0 ∧ a.2.1 = 0) ∧ ¬ (a.1 = 1 ∧ a.2.1 = 0)}


end HodgeAtoms.QRR
