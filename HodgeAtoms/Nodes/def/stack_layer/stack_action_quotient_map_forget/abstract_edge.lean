module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.Functor.Category
public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.CategoryTheory.Iso
public import Mathlib.CategoryTheory.NatTrans

/-!
# The abstract edge law

For a functor `s : X0 ⥤ Y0`, functors `EY : Y0 ⥤ TY`, `F : X0 ⥤ TY`, `UY : TY ⥤ G0`,
`qY : Y0 ⥤ G0`, `qX : X0 ⥤ G0`, natural isomorphisms `by_ : qY ≅ EY ⋙ UY` and
`bx : qX ≅ F ⋙ UY`, a functor `fM : X0 ⥤ Y0` with isomorphisms `e : s ≅ fM` and
`c : fM ⋙ EY ≅ F`, the comparison isomorphism `d` of the composite `s ≅ fM ≅ ...`
satisfies `d.app x ≫ bx.app x = by_.app (s.obj x) ≫ UY.map (a.app x)`, where
`a := e ▷ EY ≪≫ c` is the isomorphism obtained by transporting `e` along `EY`.

The second theorem identifies the composite isomorphism of the definition of
`stackActionQuotientSliceForgetComparison` (expressed through associators, unitors and
`Functor.isoWhiskerLeft/Right`) with this abstract `d`, componentwise in a category where
the associators and unitors of functors have identity components (as in `Cat`).
-/

public section

open CategoryTheory

namespace HodgeAtoms.Stack

universe v₁ v₂ v₃ v₄ v₅ v₆

variable {X0 : Type v₁} [Category.{v₂} X0] {Y0 : Type v₃} [Category.{v₄} Y0]
  {TY : Type v₅} [Category.{v₆} TY]

/-- The abstract edge law: the comparison built from `e` and `by_` and `c` satisfies the
edge equation. -/
theorem forgetComparisonEdge_abstract
    {G0 : Type*} [Category G0]
    (s : X0 ⥤ Y0) (EY : Y0 ⥤ TY) (F : X0 ⥤ TY) (UY : TY ⥤ G0)
    (qY : Y0 ⥤ G0) (qX : X0 ⥤ G0)
    (by_ : qY ≅ EY ⋙ UY) (bx : qX ≅ F ⋙ UY)
    (fM : X0 ⥤ Y0) (e : s ≅ fM) (c : fM ⋙ EY ≅ F) :
    ∀ x, (Functor.isoWhiskerRight e qY ≪≫ Functor.isoWhiskerLeft fM by_ ≪≫
        Functor.isoWhiskerRight c UY ≪≫ bx.symm).hom.app x ≫ bx.hom.app x =
      by_.hom.app (s.obj x) ≫
        UY.map ((Functor.isoWhiskerRight e EY ≪≫ c).hom.app x) := by
  intro x
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
    Functor.whiskerRight_app, Functor.whiskerLeft_app]
  rw [Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  rw [← Category.assoc, by_.hom.naturality (e.hom.app x)]
  rw [Functor.comp_map, Functor.map_comp]
  simp only [Category.assoc]

/-- The normal form of the forget-comparison isomorphism: the composite built with
associators and unitors of functors equals the abstract composite. -/
theorem forgetComparison_normalForm
    {TX : Type*} [Category TX] {G0 : Type*}
    [Category G0]
    (s : X0 ⥤ Y0) (EX : X0 ⥤ TX) (EY : Y0 ⥤ TY) (T : TX ⥤ TY) (UY : TY ⥤ G0)
    (qY : Y0 ⥤ G0) (qX : X0 ⥤ G0)
    (by_ : qY ≅ EY ⋙ UY) (bx : qX ≅ EX ⋙ (T ⋙ UY))
    (Qinv : TY ⥤ Y0) (counitIso : Qinv ⋙ EY ≅ 𝟭 TY)
    (e : s ≅ (EX ⋙ T) ⋙ Qinv) :
    (Functor.isoWhiskerRight e qY ≪≫
        Functor.isoWhiskerLeft ((EX ⋙ T) ⋙ Qinv) by_ ≪≫
        Functor.associator (EX ⋙ T) Qinv (EY ⋙ UY) ≪≫
        Functor.isoWhiskerLeft (EX ⋙ T)
          ((Functor.associator Qinv EY UY).symm ≪≫
            Functor.isoWhiskerRight counitIso UY ≪≫ Functor.leftUnitor UY) ≪≫
        Functor.associator EX T UY ≪≫ bx.symm) =
      (Functor.isoWhiskerRight e qY ≪≫
        Functor.isoWhiskerLeft ((EX ⋙ T) ⋙ Qinv) by_ ≪≫
        Functor.isoWhiskerRight
          (Functor.associator (EX ⋙ T) Qinv EY ≪≫
            Functor.isoWhiskerLeft (EX ⋙ T) counitIso ≪≫ Functor.rightUnitor (EX ⋙ T)) UY ≪≫
        bx.symm) := by
  apply Iso.ext
  apply NatTrans.ext
  funext x
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
    Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.leftUnitor_hom_app, Functor.rightUnitor_hom_app,
    Category.id_comp, Functor.map_comp]
  rw [← Functor.map_id UY ((EX ⋙ T).obj x)]

end HodgeAtoms.Stack
