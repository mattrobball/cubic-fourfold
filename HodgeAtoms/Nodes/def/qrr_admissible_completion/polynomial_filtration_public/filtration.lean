module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_filtration_public.filtrationGenerators
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.UniformSpace.Basic

@[expose] public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.QRR




/-- The two-sided ideal `I_(n+1)` of `P`. -/
def filtration {Γ J : Type} [AddCommMonoid Γ] (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ) (n : ℕ) :
    Ideal (Poly Γ degx) :=
  TwoSidedIdeal.asIdeal (TwoSidedIdeal.span (filtrationGenerators ω degx pos (n + 1)))

variable {Γ J : Type} [AddCommMonoid Γ] (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)

instance filtration_isTwoSided (n : ℕ) : (filtration ω degx pos n).IsTwoSided :=
  inferInstanceAs (TwoSidedIdeal.asIdeal (TwoSidedIdeal.span _)).IsTwoSided












end HodgeAtoms.QRR
