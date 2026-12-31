module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

noncomputable section

public section

open CategoryTheory CategoryTheory.Bicategory

namespace CategoryTheory.Pseudofunctor.ObjectProperty

universe w v u u' v'

variable {B : Type u} [Bicategory.{w, v} B]
variable {F G : Pseudofunctor B Cat.{v', u'}}
variable (P : F.ObjectProperty) [P.IsClosedUnderMapObj]
variable (Q : G.ObjectProperty) [Q.IsClosedUnderMapObj]

open scoped Pseudofunctor.StrongTrans

/-- The fibre functor of a strong transformation restricted to full subcategories of objects
satisfying object properties, when the transformation preserves the property. -/
noncomputable def restrictApp (α : F ⟶ G)
    (hPQ : ∀ {X : B} {M : F.obj X}, P.prop X M → Q.prop X ((α.app X).toFunctor.obj M))
    (X : B) : P.Obj X ⥤ Q.Obj X :=
  (Q.prop X).lift ((P.prop X).ι ⋙ (α.app X).toFunctor) (fun M => hPQ M.property)

/-- Restrict a strong transformation to full subcategories of objects satisfying object
properties, when the transformation preserves the property. -/
noncomputable def restrictStrongTrans (α : F ⟶ G)
    (hPQ : ∀ {X : B} {M : F.obj X}, P.prop X M → Q.prop X ((α.app X).toFunctor.obj M)) :
    P.fullsubcategory ⟶ Q.fullsubcategory where
  app X := Cat.Hom.ofFunctor (restrictApp P Q α hPQ X)
  naturality {X Y} f :=
    Cat.Hom.isoMk (NatIso.ofComponents
      (fun M => ObjectProperty.isoMk (Q.prop Y) ((Cat.Hom.toNatIso (α.naturality f)).app M.obj))
      (fun {M N} φ => by
        apply ObjectProperty.hom_ext
        simp only [Functor.comp_map, ObjectProperty.FullSubcategory.comp_hom,
          ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom,
          ObjectProperty.map_map_hom, restrictApp, ObjectProperty.lift_map,
          ObjectProperty.ι_map]
        exact (Cat.Hom.toNatIso (α.naturality f)).hom.naturality φ.hom))
  naturality_naturality {X Y} {f g} η := by
    apply Cat.Hom₂.ext
    ext M
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app]
    apply ObjectProperty.hom_ext
    have hwide := congrArg (fun t => t.toNatTrans.app M.obj) (α.naturality_naturality η)
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.isoMk_hom,
      ObjectProperty.homMk_hom, ObjectProperty.map₂_app_hom, restrictApp,
      ObjectProperty.lift_map, ObjectProperty.ι_map] at hwide ⊢
    exact hwide
  naturality_id X := by
    apply Cat.Hom₂.ext
    ext M
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.eqToHom_app, Cat.leftUnitor_hom_app, Cat.rightUnitor_inv_app,
      Cat.Hom.isoMk_hom, Cat.Hom.isoMk_inv, NatTrans.toCatHom₂_toNatTrans,
      Functor.toCatHom_toFunctor, ObjectProperty.FullSubcategory.id_hom,
      ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.isoMk_hom,
      ObjectProperty.isoMk_inv, ObjectProperty.homMk_hom,
      Pseudofunctor.ObjectProperty.fullsubcategory_mapId,
      ObjectProperty.mapId_hom_app, restrictApp, ObjectProperty.lift_map,
      ObjectProperty.ι_map, Category.comp_id, Category.id_comp]
    apply ObjectProperty.hom_ext
    have hwide := congrArg (fun t => t.toNatTrans.app M.obj) (α.naturality_id X)
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.eqToHom_app, Cat.leftUnitor_hom_app, Cat.rightUnitor_inv_app,
      Cat.Hom.isoMk_hom, Cat.Hom.isoMk_inv, NatTrans.toCatHom₂_toNatTrans,
      Functor.toCatHom_toFunctor, ObjectProperty.FullSubcategory.id_hom,
      ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.isoMk_hom,
      ObjectProperty.isoMk_inv, ObjectProperty.homMk_hom,
      Pseudofunctor.ObjectProperty.fullsubcategory_mapId,
      ObjectProperty.mapId_hom_app, restrictApp, ObjectProperty.lift_map,
      ObjectProperty.ι_map, ObjectProperty.map_map_hom,
      Category.comp_id, Category.id_comp] at hwide ⊢
    exact hwide
  naturality_comp {X Y Z} f g := by
    apply Cat.Hom₂.ext
    ext M
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.eqToHom_app, Cat.associator_hom_app, Cat.associator_inv_app,
      Cat.Hom.isoMk_hom, Cat.Hom.isoMk_inv, NatTrans.toCatHom₂_toNatTrans,
      Functor.toCatHom_toFunctor, ObjectProperty.FullSubcategory.comp_hom,
      ObjectProperty.isoMk_hom, ObjectProperty.isoMk_inv,
      ObjectProperty.homMk_hom, Pseudofunctor.ObjectProperty.fullsubcategory_mapComp,
      ObjectProperty.mapComp_hom_app, restrictApp, ObjectProperty.lift_map,
      ObjectProperty.ι_map, Category.comp_id, Category.id_comp]
    apply ObjectProperty.hom_ext
    have hwide := congrArg (fun t => t.toNatTrans.app M.obj) (α.naturality_comp f g)
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.eqToHom_app, Cat.associator_hom_app, Cat.associator_inv_app,
      Cat.Hom.isoMk_hom, Cat.Hom.isoMk_inv, NatTrans.toCatHom₂_toNatTrans,
      Functor.toCatHom_toFunctor, ObjectProperty.FullSubcategory.comp_hom,
      ObjectProperty.isoMk_hom, ObjectProperty.isoMk_inv,
      ObjectProperty.homMk_hom, Pseudofunctor.ObjectProperty.fullsubcategory_mapComp,
      ObjectProperty.mapComp_hom_app, ObjectProperty.map_map_hom,
      restrictApp, ObjectProperty.lift_map, ObjectProperty.ι_map,
      Category.comp_id, Category.id_comp] at hwide ⊢
    exact hwide

end CategoryTheory.Pseudofunctor.ObjectProperty

end

end
