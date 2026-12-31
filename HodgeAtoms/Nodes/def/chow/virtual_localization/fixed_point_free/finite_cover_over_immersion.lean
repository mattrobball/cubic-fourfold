module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A finite surjection onto a locally closed stratum pulls back to a finite
surjection along any morphism with image in that stratum, even for a nonreduced source. -/
theorem finite_surjective_pullback_over_immersion {X W V D : Scheme.{u}}
    (f : X ⟶ W) (i : W ⟶ V) (d : D ⟶ V)
    [IsFinite f] [Surjective f] [AlgebraicGeometry.IsImmersion i]
    (hd : Set.range d ⊆ Set.range i) :
    IsFinite (pullback.snd (f ≫ i) d) ∧ Surjective (pullback.snd (f ≫ i) d) := by
  have hs : Surjective (pullback.snd i d) := by
    refine ⟨fun y => ?_⟩
    obtain ⟨w, hw⟩ := hd ⟨y, rfl⟩
    obtain ⟨z, _, hz⟩ := Scheme.Pullback.exists_preimage_pullback (f := i) (g := d) w y hw
    exact ⟨z, hz⟩
  have : AlgebraicGeometry.IsClosedImmersion (pullback.snd i d) := by
    apply AlgebraicGeometry.IsClosedImmersion.of_isPreimmersion
    rw [Set.range_eq_univ.mpr hs.surj]
    exact isClosed_univ
  rw [← pullbackRightPullbackFstIso_inv_snd_snd i d f]
  exact ⟨inferInstance, inferInstance⟩

end HodgeAtoms.Stack
