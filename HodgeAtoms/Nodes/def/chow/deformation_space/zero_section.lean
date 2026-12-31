module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.deformation_space
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import HodgeAtoms.Nodes.«def».chow.deformation_special_fibre
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-! # The deformation space over the zero section of the affine line -/

public section

universe u

namespace HodgeAtoms

open AlgebraicGeometry CategoryTheory Limits

/-- The zero section of the affine line over a scheme is a closed immersion. -/
theorem isClosedImmersion_affineLine_zeroSection (B : Scheme.{u}) :
    IsClosedImmersion (AffineSpace.homOfVector (n := PUnit.{u + 1}) (𝟙 B) fun _ => 0) := by
  have h : IsClosedImmersion (AffineSpace.homOfVector (n := PUnit.{u + 1}) (𝟙 B) (fun _ => 0) ≫
      (𝔸(PUnit.{u + 1}; B) ↘ B)) := by
    rw [AffineSpace.homOfVector_over]
    infer_instance
  exact IsClosedImmersion.of_comp _ (𝔸(PUnit.{u + 1}; B) ↘ B)

/-- A morphism to the affine line whose coordinate vanishes factors through the zero section. -/
theorem eq_zeroSection_of_coord_eq_zero {T E : Scheme.{u}} (r : E ⟶ 𝔸(PUnit.{u + 1}; T))
    (hr : ∀ k, r.appTop (AffineSpace.coord T k) = 0) :
    r = (r ≫ (𝔸(PUnit.{u + 1}; T) ↘ T)) ≫ AffineSpace.homOfVector (𝟙 T) fun _ => 0 := by
  refine AffineSpace.hom_ext ?_ fun k => ?_
  · rw [Category.assoc, AffineSpace.homOfVector_over, Category.comp_id]
  · rw [hr, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.homOfVector_appTop_coord,
      map_zero]

/-- Let `i : U ⟶ T` be a closed immersion of schemes over `B`. If the parameter of a point `s` of the
deformation space of `i` is zero, then the image of `s` in `T` lies in `U`. -/
theorem exists_factor_centre_of_zero {U T B E : Scheme.{u}} (i : U ⟶ T) [IsClosedImmersion i]
    (b : T ⟶ B) (s : E ⟶ (Scheme.IdealSheafData.deformationSpace i.ker).left) (g : E ⟶ B)
    (h : s ≫ (Scheme.IdealSheafData.deformationSpace i.ker).hom ≫ AffineSpace.map PUnit.{u + 1} b =
      g ≫ AffineSpace.homOfVector (𝟙 B) fun _ => 0) :
    ∃ f : E ⟶ U, f ≫ i =
      s ≫ (Scheme.IdealSheafData.deformationSpace i.ker).hom ≫ (𝔸(PUnit.{u + 1}; T) ↘ T) := by
  let r : E ⟶ 𝔸(PUnit.{u + 1}; T) := s ≫ (Scheme.IdealSheafData.deformationSpace i.ker).hom
  have h' : r ≫ AffineSpace.map PUnit.{u + 1} b = g ≫ AffineSpace.homOfVector (𝟙 B) fun _ => 0 :=
    (Category.assoc _ _ _).trans h
  have hc : ∀ k, r.appTop (AffineSpace.coord T k) = 0 := fun k => by
    have e := congrArg (fun m : E ⟶ 𝔸(PUnit.{u + 1}; B) => m.appTop (AffineSpace.coord B k)) h'
    simpa only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.map_appTop_coord,
      AffineSpace.homOfVector_appTop_coord, map_zero] using e
  let l : E ⟶ pullback (Scheme.IdealSheafData.deformationSpace i.ker).hom
      (AffineSpace.homOfVector (𝟙 T) fun _ => 0) :=
    pullback.lift s (r ≫ (𝔸(PUnit.{u + 1}; T) ↘ T)) (eq_zeroSection_of_coord_eq_zero r hc)
  have hl : l ≫ pullback.snd _ _ = r ≫ (𝔸(PUnit.{u + 1}; T) ↘ T) := pullback.lift_snd _ _ _
  obtain ⟨e⟩ := Scheme.IdealSheafData.deformationSpace_fiber_zero i.ker
  have w := Over.w e.hom
  dsimp only [Over.mk_hom] at w
  have hk : i.ker ≤ (i.ker.subschemeι).ker := by rw [Scheme.IdealSheafData.ker_subschemeι]
  refine ⟨((l ≫ e.hom.left) ≫ i.ker.subschemeι.normalConeToBase) ≫
    IsClosedImmersion.lift i i.ker.subschemeι hk, ?_⟩
  rw [Category.assoc, IsClosedImmersion.lift_fac, Category.assoc, Category.assoc]
  refine (congrArg (fun m => l ≫ m) w).trans (hl.trans (Category.assoc _ _ _))

end HodgeAtoms
