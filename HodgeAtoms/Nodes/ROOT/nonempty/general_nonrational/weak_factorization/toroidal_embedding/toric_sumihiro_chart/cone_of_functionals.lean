module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Basic
public import TauCeti.Geometry.Toric.Algebraic.Cone.Basic
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# The cone of a semigroup of characters cut out by finitely many lattice vectors
-/

public section

open TauCeti.Toric

namespace HodgeAtoms

/-- Let `S` be the semigroup of the characters of a lattice which are nonnegative on finitely many
lattice vectors. If every character is a difference of two elements of `S`, then `S` is the dual
semigroup of a strongly convex rational polyhedral cone. -/
theorem exists_isToricCone_dualSemigroup_eq {N V : Type*} [AddCommGroup N] [AddCommGroup V]
    [Module ℝ V] {i : N →+ V} (hi : IsIntegralLattice i) (S : AddSubmonoid (N →+ ℤ))
    (F : Finset N) (hF : ∀ m, m ∈ S ↔ ∀ n ∈ F, 0 ≤ m n)
    (hS : ∀ m : N →+ ℤ, ∃ a ∈ S, a + m ∈ S) :
    ∃ σ : PointedCone ℝ V, IsToricCone i σ ∧ dualSemigroup hi σ = S := by
  have hdual : dualSemigroup hi (PointedCone.hull ℝ (i '' (F : Set N))) = S := by
    ext m
    rw [mem_dualSemigroup_hull_image, hF]
    exact Iff.rfl
  refine ⟨_, ⟨isLatticeRational_iff.2 ⟨F, rfl⟩, ?_⟩, hdual⟩
  intro x hx hx0 hnx
  have h1 : ∀ m ∈ S, hi.realCharacter m x = 0 := by
    intro m hm
    rw [← hdual, mem_dualSemigroup] at hm
    have h2 := hm hx
    have h3 := hm hnx
    rw [map_neg] at h3
    linarith
  have h2 : ∀ m, hi.realCharacter m x = 0 := by
    intro m
    obtain ⟨a, ha, ham⟩ := hS m
    have h3 := h1 _ ham
    rwa [map_add, LinearMap.add_apply, h1 a ha, zero_add] at h3
  have := hi.free
  let b := Module.Free.chooseBasis ℤ N
  refine hx0 ((hi.isBaseChange.basis b).repr.injective (Finsupp.ext fun j => ?_))
  have h3 := h2 (b.coord j).toAddMonoidHom
  rw [hi.realCharacter_coord] at h3
  simpa using h3

end HodgeAtoms
