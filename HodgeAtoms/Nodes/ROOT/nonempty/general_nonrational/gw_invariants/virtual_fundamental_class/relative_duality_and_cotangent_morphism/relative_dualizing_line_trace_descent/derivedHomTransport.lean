module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Perfect.RelativeDescentDerivedHom.HomSystem
public import StacksFrontier.AlgebraicGeometry.Modules.DerivedPullbackOpensHomGlueing
public import Mathlib.CategoryTheory.Shift.ShiftedHom

public section

open CategoryTheory AlgebraicGeometry
open Stacks.DerivedPullback (schemeFactorHom schemeFactorHom_comp schemeFactorIso)
open Stacks.AlgebraicGeometry.Scheme.DerivedPullbackOpensGlueing (resComp pullbackLE
  existsUnique_hom_of_derivedPullback_opens)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

local notation "B[" f "]" =>
  Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
    (LocallyRingedSpace.Hom.toShHom (Scheme.Hom.toLRSHom f))

/-- The transport of a map along a factorisation, written out. -/
theorem schemeFactorHom_eq {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (k : X ⟶ Z) (h : f ≫ g = k)
    (K L : DerivedCategory Z.Modules) (φ : B[g].obj K ⟶ B[g].obj L) :
    schemeFactorHom f g k h K L φ = (schemeFactorIso f g k h).inv.app K ≫ B[f].map φ ≫
      (schemeFactorIso f g k h).hom.app L := by
  rfl

/-- The transport of the pullback of a map on the target is the pullback of that map. -/
theorem schemeFactorHom_map {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (k : X ⟶ Z) (h : f ≫ g = k)
    (K L : DerivedCategory Z.Modules) (φ : K ⟶ L) :
    schemeFactorHom f g k h K L (B[g].map φ) = B[k].map φ := by
  rw [schemeFactorHom_eq]
  have n1 := (schemeFactorIso f g k h).hom.naturality φ
  exact (congrArg ((schemeFactorIso f g k h).inv.app K ≫ ·) n1).trans
    ((schemeFactorIso f g k h).inv_hom_id_app_assoc K _)

/-- The library's comparison of restrictions to two opens is the comparison of a factorisation. -/
theorem resComp_eq {P : Scheme.{u}} {U V : P.Opens} (hVU : V ≤ U) (K : DerivedCategory P.Modules) :
    resComp hVU K = (schemeFactorIso (P.homOfLE hVU) U.ι V.ι (P.homOfLE_ι hVU)).app K := by
  have key {X Y : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ P) (k : X ⟶ P) (h : f ≫ g = k) :
      Stacks.AlgebraicGeometry.Scheme.derivedPullbackCompObj f g K ≪≫
        Stacks.AlgebraicGeometry.Scheme.derivedPullbackCongrObj h K = (schemeFactorIso f g k h).app K := by
    subst h
    exact Iso.trans_refl _
  exact key _ _ _ _

/-- The derived pullback along an isomorphism of schemes is faithful. -/
theorem faithful_derivedPullback_of_iso {X Y : Scheme.{u}} (e : X ≅ Y) : B[e.hom].Faithful :=
  (Stacks.Cohomology.DerivedPullbackAlongIso.derivedPullbackEquivalence
    ((Scheme.forgetToLocallyRingedSpace ⋙ LocallyRingedSpace.forgetToSheafedSpace).mapIso
      e)).faithful_functor

/-- The vanishing of maps of a degree passes along an isomorphism of charts. -/
theorem subsingleton_shiftedHom_of_chart_iso {X Y Z : Scheme.{u}} (e : X ≅ Y) (g : Y ⟶ Z) (k : X ⟶ Z)
    (h : e.hom ≫ g = k) (K L : DerivedCategory Z.Modules) (n : ℤ)
    (hn : Subsingleton (ShiftedHom (B[k].obj K) (B[k].obj L) n)) :
    Subsingleton (ShiftedHom (B[g].obj K) (B[g].obj L) n) := by
  have hf := faithful_derivedPullback_of_iso e
  refine Stacks.DerivedGlueing.subsingleton_shiftedHom_of_faithful B[e.hom] _ _ n ?_
  exact Stacks.DerivedGlueing.subsingleton_shiftedHom_of_iso ((schemeFactorIso e.hom g k h).app K)
    ((schemeFactorIso e.hom g k h).app L) n hn

end HodgeAtoms
