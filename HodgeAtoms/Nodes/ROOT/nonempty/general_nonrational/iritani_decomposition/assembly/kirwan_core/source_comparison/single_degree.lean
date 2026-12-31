module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient
public import Mathlib.Algebra.DirectSum.Basic

import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient.api

/-!
The restricted coefficient of a column that is concentrated in one degree.
-/

public section

namespace HodgeAtoms

/-- The signed restriction of the zero coefficient family is zero. -/
theorem finiteSliceRestrictionCoefficient_zero_family
    {K J M : Type} [Fintype K] [LinearOrder K] [LinearOrder J] [AddCommGroup M] [Module ℂ M]
    (parity : K → ZMod 2) (c : K → J →₀ ℂ) (n : K →₀ ℕ) :
    finiteSliceRestrictionCoefficient parity c (fun _ => (0 : M)) n = 0 := by
  by_contra h
  obtain ⟨_, _, _, h0⟩ := finiteSliceRestrictionCoefficient_exists_term parity c _ n h
  exact h0 rfl

/-- If a column is a nonzero class of a single degree, the restriction of the sum over its support
is the restriction of its one term. -/
theorem finiteSliceRestrictionCoefficient_sum_support_of
    {K J M : Type} [Fintype K] [LinearOrder K] [LinearOrder J] [AddCommGroup M] [Module ℂ M]
    {V : ℕ → Type} [∀ q, AddCommMonoid (V q)] [∀ q (x : V q), Decidable (x ≠ 0)]
    (parity : K → ZMod 2) (c : K → J →₀ ℂ) (n : K →₀ ℕ)
    (f : ∀ q, V q → (J →₀ ℕ) → M) (q : ℕ) (x : V q) (hx : x ≠ 0) :
    finiteSliceRestrictionCoefficient parity c
        (fun m => ∑ p ∈ DFinsupp.support (DirectSum.of V q x), f p (DirectSum.of V q x p) m) n =
      finiteSliceRestrictionCoefficient parity c (fun m => f q (DirectSum.of V q x q) m) n := by
  rw [DirectSum.support_of q x hx]
  simp only [Finset.sum_singleton]

/-- The same statement for a restriction that is taken only under a condition. -/
theorem finiteSliceRestrictionCoefficient_ite_sum_support_of
    {K J M : Type} [Fintype K] [LinearOrder K] [LinearOrder J] [AddCommGroup M] [Module ℂ M]
    {V : ℕ → Type} [∀ q, AddCommMonoid (V q)] [∀ q (x : V q), Decidable (x ≠ 0)]
    (parity : K → ZMod 2) (c : K → J →₀ ℂ) (n : K →₀ ℕ) (p : Prop) [Decidable p]
    (f : ∀ q, V q → (J →₀ ℕ) → M) (q : ℕ) (x : V q) (hx : x ≠ 0) :
    (if p then finiteSliceRestrictionCoefficient parity c
        (fun m => ∑ p ∈ DFinsupp.support (DirectSum.of V q x), f p (DirectSum.of V q x p) m) n
      else 0) =
      finiteSliceRestrictionCoefficient parity c
        (fun m => if p then f q (DirectSum.of V q x q) m else 0) n := by
  by_cases h : p
  · simp only [if_pos h]
    exact finiteSliceRestrictionCoefficient_sum_support_of parity c n f q x hx
  · simp only [if_neg h]
    exact (finiteSliceRestrictionCoefficient_zero_family parity c n).symm

end HodgeAtoms
