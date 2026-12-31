module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.RingTheory.Flat.Rank

@[expose] public section

open CategoryTheory
open scoped TensorProduct

universe u

/-- The fixed-rank hypotheses for an existing cochain complex in degrees `-1, 0`. -/
@[blueprint "affine_two_term_projective_ranks"]
structure HodgeAtoms.HasTwoTermProjectiveRanks
    {A : Type u} [CommRing A] (K : CochainComplex (ModuleCat.{u} A) ℤ) (r₀ r₁ : ℕ) : Prop where
  support : ∀ j : ℤ, j ≠ -1 → j ≠ 0 → Subsingleton (K.X j)
  finite₀ : Module.Finite A (K.X 0)
  projective₀ : Module.Projective A (K.X 0)
  finite₁ : Module.Finite A (K.X (-1))
  projective₁ : Module.Projective A (K.X (-1))
  rank₀ : ∀ p, Module.rankAtStalk (R := A) (K.X 0) p = r₀
  rank₁ : ∀ p, Module.rankAtStalk (R := A) (K.X (-1)) p = r₁
