module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic

public section

/-- For a chosen cobordism's family of character ideals, the associated indexed
torific product is balanced when it is that product and the character sum is
zero.  This is the condition of AKMW, *Torification and factorization of
birational maps*, arXiv:math/9904135v4, TeX lines 2487-2491; it is distinct
from Hironaka differential D-balancedness. -/
@[blueprint "change.479c36b51bdea66026bd46a2"]
def akmwBalancedTorificIdeal {B : AlgebraicGeometry.Scheme}
    (Ic : ℤ → B.IdealSheafData) (μ : ℕ) (c : Fin μ → ℤ)
    (I : B.IdealSheafData) : Prop :=
  I = ∏ j : Fin μ, Ic (c j) ∧ ∑ j : Fin μ, c j = 0

/-- Unfolding lemma for `akmwBalancedTorificIdeal`: it holds exactly when the product
equality and the zero character sum hold. -/
theorem akmwBalancedTorificIdeal_iff {B : AlgebraicGeometry.Scheme}
    (Ic : ℤ → B.IdealSheafData) (μ : ℕ) (c : Fin μ → ℤ)
    (I : B.IdealSheafData) :
    akmwBalancedTorificIdeal Ic μ c I ↔
      I = ∏ j : Fin μ, Ic (c j) ∧ ∑ j : Fin μ, c j = 0 :=
  Iff.rfl
