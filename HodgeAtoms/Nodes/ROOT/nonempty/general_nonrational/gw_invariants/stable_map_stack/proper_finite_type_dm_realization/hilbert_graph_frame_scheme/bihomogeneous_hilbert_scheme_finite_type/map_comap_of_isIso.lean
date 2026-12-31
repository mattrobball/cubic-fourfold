module
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

public section
open CategoryTheory AlgebraicGeometry Scheme.IdealSheafData

universe u

namespace HodgeAtoms.BihomogeneousHilbert

/-- Pushforward of ideal sheaves is a left inverse to pullback along an isomorphism of
schemes. -/
theorem map_comap_of_isIso {X Y : Scheme.{u}} {f : X ⟶ Y} [IsIso f] (J : Y.IdealSheafData) :
    (J.comap f).map f = J := by
  have hreflect : ∀ {A B : Y.IdealSheafData}, A.comap f ≤ B.comap f → A ≤ B := by
    intro A B h
    have h2 := comap_mono (inv f) h
    dsimp only at h2
    rwa [← comap_comp, IsIso.inv_hom_id, comap_id, ← comap_comp, IsIso.inv_hom_id,
      comap_id] at h2
  exact le_antisymm (hreflect (comap_map_le (J.comap f) f)) (le_map_comap J f)

/-- Pullback of ideal sheaves is a left inverse to pushforward along an isomorphism of
schemes. -/
theorem comap_map_of_isIso {X Y : Scheme.{u}} {f : X ⟶ Y} [IsIso f] (I : X.IdealSheafData) :
    (I.map f).comap f = I := by
  have h1 : I.comap (inv f) ≤ I.map f := by
    rw [le_map_iff_comap_le, ← comap_comp I f (inv f), IsIso.hom_inv_id, comap_id]
  have h2 := comap_mono f h1
  dsimp only at h2
  rw [← comap_comp I f (inv f), IsIso.hom_inv_id, comap_id] at h2
  exact le_antisymm (comap_map_le I f) h2

end HodgeAtoms.BihomogeneousHilbert
