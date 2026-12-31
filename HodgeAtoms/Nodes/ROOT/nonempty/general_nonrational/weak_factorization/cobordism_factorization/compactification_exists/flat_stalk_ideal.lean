module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.Tactic.Algebraize

public section

open AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- A flat local homomorphism of local rings reflects equality of ideals:
if `I` and `J` in the source have the same extension to the target, then
`I = J`. This is faithful flatness of a flat local homomorphism
(`Module.FaithfullyFlat.of_flat_of_isLocalHom`, Stacks Tag 00HQ at the
local rings), applied with `Ideal.comap_map_eq_self_of_faithfullyFlat`. -/
theorem ideal_eq_of_map_eq_of_flat {A B : Type*} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] (φ : A →+* B) [IsLocalHom φ] (hφ : φ.Flat)
    {I J : Ideal A} (h : I.map φ = J.map φ) : I = J := by
  algebraize [φ]
  have hflat : Module.Flat A B := hφ
  have hlocal : IsLocalHom (algebraMap A B) := inferInstanceAs (IsLocalHom φ)
  have _hff : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := B) I,
    ← Ideal.comap_map_eq_self_of_faithfullyFlat (B := B) J]
  exact congrArg (Ideal.comap (algebraMap A B)) h

/-- Along a flat morphism of schemes, equality of the stalk ideals of the
pullbacks of two ideal sheaves at a point implies equality of their stalk
ideals at the image point: the stalk map is a flat local homomorphism, so
`ideal_eq_of_map_eq_of_flat` applies. -/
theorem stalkIdeal_eq_of_comap_stalkIdeal_eq {X Z : Scheme.{u}} (a : Z ⟶ X)
    [Flat a] (I₁ I₂ : X.IdealSheafData) (z : Z)
    (h : (I₁.comap a).stalkIdeal z = (I₂.comap a).stalkIdeal z) :
    I₁.stalkIdeal (a z) = I₂.stalkIdeal (a z) := by
  rw [Scheme.IdealSheafData.stalkIdeal_comap, Scheme.IdealSheafData.stalkIdeal_comap] at h
  exact ideal_eq_of_map_eq_of_flat (a.stalkMap z).hom (Flat.stalkMap a z) h

end HodgeAtoms
