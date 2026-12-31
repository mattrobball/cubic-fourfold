module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import HodgeAtoms.Nodes.«def».chow.deformation_space.regular_germs
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_closed_substack.flat_regular

public section
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
namespace HodgeAtoms.Stack

/-- On an affine chart of the deformation the punctured open is the
basic open of the parameter. On a flat family in that chart the image
of this parameter is regular. -/
theorem regularSpecialization_parameterRegular {R : CommRingCat.{0}} {A C : Type}
    [CommRing A] [CommRing C] (p : Spec (.of A) ⟶ 𝔸(PUnit.{1}; Spec R)) (t : A)
    (ht : p.appTop (AffineSpace.coord (Spec R) PUnit.unit) = (Scheme.ΓSpecIso (.of A)).inv t)
    (a : A →+* C) [Flat (Spec.map (CommRingCat.ofHom a) ≫ p)] :
    p ⁻¹ᵁ (𝔸(PUnit.{1}; Spec R)).basicOpen (AffineSpace.coord (Spec R) PUnit.unit) =
      PrimeSpectrum.basicOpen t ∧ IsSMulRegular C (a t) := by
  refine ⟨by rw [Scheme.preimage_basicOpen_top, ht, basicOpen_eq_of_affine], ?_⟩
  let v := Spec.map (CommRingCat.ofHom a)
  have hs := isSMulRegular_of_germ _ (isSMulRegular_germ_coord_of_flat (v ≫ p))
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, ht] at hs
  have he : (Scheme.ΓSpecIso (.of C)).inv (a t) =
      v.appTop ((Scheme.ΓSpecIso (.of A)).inv t) :=
    ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom a)) t
  rw [← he] at hs
  intro x y h
  apply ((ConcreteCategory.isIso_iff_bijective (Scheme.ΓSpecIso (.of C)).inv).mp inferInstance).1
  apply hs
  simpa only [smul_eq_mul, map_mul] using congrArg (Scheme.ΓSpecIso (.of C)).inv.hom h

end HodgeAtoms.Stack
