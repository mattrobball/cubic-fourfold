module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
public import Mathlib.CategoryTheory.EssentiallySmall

/-!
# Shrinking the morphism sets of the fibres of a pseudofunctor into `Cat`

Library material: offer upstream (Mathlib, next to `CategoryTheory.ShrinkHoms`).

Let `F` be a pseudofunctor from a bicategory `B` to `Cat.{v, u}` whose values are all locally
`w`-small categories. Replacing every value `F b` by Mathlib's `ShrinkHoms (F b)` (the same objects,
morphism sets replaced by `w`-small models) and transporting the functors `F f`, the natural
transformations `F η` and the comparison isomorphisms of `F` along the equivalences
`ShrinkHoms.equivalence` gives a pseudofunctor `B ⥤ᵖ Cat.{w, u}`.
-/

@[expose] public noncomputable section

open CategoryTheory Bicategory

namespace HodgeAtoms

namespace Stack

universe w w₁ v₁ u₁ v u

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]

/-- The inverse of `ShrinkHoms.equivalence` undoes its functor on morphisms. -/
@[simp]
theorem shrinkHoms_inverse_map_functor_map {C : Type u} [Category.{v} C] [LocallySmall.{w} C]
    {X Y : C} (f : X ⟶ Y) :
    (ShrinkHoms.inverse C).map ((ShrinkHoms.functor C).map f) = f :=
  Equiv.symm_apply_apply _ _

set_option linter.unusedSimpArgs false in
/-- For a pseudofunctor `F : B ⥤ᵖ Cat.{v, u}` all of whose values are locally `w`-small, the
pseudofunctor `B ⥤ᵖ Cat.{w, u}` sending `b` to `ShrinkHoms (F b)`, a 1-morphism `f` to
`ShrinkHoms.inverse ⋙ F f ⋙ ShrinkHoms.functor`, a 2-morphism `η` to the correspondingly whiskered
natural transformation, and with unit and composition isomorphisms the images under
`ShrinkHoms.functor` of those of `F`. -/
@[blueprint "def.stack_layer.pseudofunctor_shrink_homs"]
def Pseudofunctor.shrinkHoms (F : B ⥤ᵖ Cat.{v, u}) [∀ b, LocallySmall.{w} (F.obj b)] :
    B ⥤ᵖ Cat.{w, u} where
  obj b := Cat.of (ShrinkHoms (F.obj b))
  map {a b} f := (ShrinkHoms.inverse (F.obj a) ⋙ (F.map f).toFunctor ⋙
    ShrinkHoms.functor (F.obj b)).toCatHom
  map₂ {a b} _ _ η := NatTrans.toCatHom₂ (Functor.whiskerLeft (ShrinkHoms.inverse (F.obj a))
    (Functor.whiskerRight (F.map₂ η).toNatTrans (ShrinkHoms.functor (F.obj b))))
  map₂_id := by
    intro a b f
    apply Cat.Hom₂.ext
    ext X
    apply (ShrinkHoms.inverse (F.obj b)).map_injective
    try simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.associator_hom_app, Cat.associator_inv_app, Cat.leftUnitor_hom_app,
      Cat.rightUnitor_hom_app, Cat.Hom.isoMk_hom, Cat.Hom.isoMk_inv,
      NatTrans.toCatHom₂_toNatTrans, NatIso.ofComponents_hom_app, NatIso.ofComponents_inv_app,
      Functor.toCatHom_toFunctor, Cat.Hom₂.id_app, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, Functor.map_comp, Functor.map_id, Functor.comp_map,
      Functor.mapIso_hom, Functor.mapIso_inv, shrinkHoms_inverse_map_functor_map,
      Cat.Hom.comp_toFunctor, Cat.Hom.comp_map, Cat.Hom.id_map, Cat.eqToHom_app, eqToHom_refl,
      Category.id_comp, Category.comp_id]
    try dsimp [-ShrinkHoms.inverse_map, -ShrinkHoms.functor_map, -ShrinkHoms.inverse_obj,
      -ShrinkHoms.functor_obj]
    iterate 3 (try erw [NatIso.ofComponents_hom_app])
    iterate 3 (try erw [NatIso.ofComponents_inv_app])
    iterate 3 (try erw [Functor.mapIso_hom])
    iterate 3 (try erw [Functor.mapIso_inv])
    iterate 3 (try erw [Functor.comp_map])
    iterate 6 (try erw [shrinkHoms_inverse_map_functor_map])
    try simp only [Functor.map_comp, Functor.map_id, shrinkHoms_inverse_map_functor_map,
      Category.id_comp, Category.comp_id]
    rw [PrelaxFunctor.map₂_id]
    rfl
  map₂_comp := by
    intro a b f g h η θ
    apply Cat.Hom₂.ext
    ext X
    apply (ShrinkHoms.inverse (F.obj b)).map_injective
    try simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.associator_hom_app, Cat.associator_inv_app, Cat.leftUnitor_hom_app,
      Cat.rightUnitor_hom_app, Cat.Hom.isoMk_hom, Cat.Hom.isoMk_inv,
      NatTrans.toCatHom₂_toNatTrans, NatIso.ofComponents_hom_app, NatIso.ofComponents_inv_app,
      Functor.toCatHom_toFunctor, Cat.Hom₂.id_app, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, Functor.map_comp, Functor.map_id, Functor.comp_map,
      Functor.mapIso_hom, Functor.mapIso_inv, shrinkHoms_inverse_map_functor_map,
      Cat.Hom.comp_toFunctor, Cat.Hom.comp_map, Cat.Hom.id_map, Cat.eqToHom_app, eqToHom_refl,
      Category.id_comp, Category.comp_id]
    try dsimp [-ShrinkHoms.inverse_map, -ShrinkHoms.functor_map, -ShrinkHoms.inverse_obj,
      -ShrinkHoms.functor_obj]
    iterate 3 (try erw [NatIso.ofComponents_hom_app])
    iterate 3 (try erw [NatIso.ofComponents_inv_app])
    iterate 3 (try erw [Functor.mapIso_hom])
    iterate 3 (try erw [Functor.mapIso_inv])
    iterate 3 (try erw [Functor.comp_map])
    iterate 6 (try erw [shrinkHoms_inverse_map_functor_map])
    try simp only [Functor.map_comp, Functor.map_id, shrinkHoms_inverse_map_functor_map,
      Category.id_comp, Category.comp_id]
    rw [PrelaxFunctor.map₂_comp]
    rfl
  mapId b := Cat.Hom.isoMk (NatIso.ofComponents
    (fun X => (ShrinkHoms.functor (F.obj b)).mapIso ((Cat.Hom.toNatIso (F.mapId b)).app X))
    (by
      intro X Y φ
      apply (ShrinkHoms.inverse (F.obj b)).map_injective
      try simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
        Cat.associator_hom_app, Cat.associator_inv_app, Cat.leftUnitor_hom_app,
        Cat.rightUnitor_hom_app, Cat.Hom.isoMk_hom, Cat.Hom.isoMk_inv,
        NatTrans.toCatHom₂_toNatTrans, NatIso.ofComponents_hom_app, NatIso.ofComponents_inv_app,
        Functor.toCatHom_toFunctor, Cat.Hom₂.id_app, Functor.whiskerLeft_app,
        Functor.whiskerRight_app, Functor.map_comp, Functor.map_id, Functor.comp_map,
        Functor.mapIso_hom, Functor.mapIso_inv, shrinkHoms_inverse_map_functor_map,
        Cat.Hom.comp_toFunctor, Cat.Hom.comp_map, Cat.Hom.id_map, Cat.eqToHom_app, eqToHom_refl,
        Category.id_comp, Category.comp_id]
      try dsimp [-ShrinkHoms.inverse_map, -ShrinkHoms.functor_map, -ShrinkHoms.inverse_obj,
        -ShrinkHoms.functor_obj]
      iterate 3 (try erw [NatIso.ofComponents_hom_app])
      iterate 3 (try erw [NatIso.ofComponents_inv_app])
      iterate 3 (try erw [Functor.mapIso_hom])
      iterate 3 (try erw [Functor.mapIso_inv])
      iterate 3 (try erw [Functor.comp_map])
      iterate 6 (try erw [shrinkHoms_inverse_map_functor_map])
      try simp only [Functor.map_comp, Functor.map_id, shrinkHoms_inverse_map_functor_map,
        Category.id_comp, Category.comp_id]
      exact (Cat.Hom.toNatIso (F.mapId b)).hom.naturality _))
  mapComp {a b c} f g := Cat.Hom.isoMk (NatIso.ofComponents
    (fun X => (ShrinkHoms.functor (F.obj c)).mapIso ((Cat.Hom.toNatIso (F.mapComp f g)).app X))
    (by
      intro X Y φ
      apply (ShrinkHoms.inverse (F.obj c)).map_injective
      try simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
        Cat.associator_hom_app, Cat.associator_inv_app, Cat.leftUnitor_hom_app,
        Cat.rightUnitor_hom_app, Cat.Hom.isoMk_hom, Cat.Hom.isoMk_inv,
        NatTrans.toCatHom₂_toNatTrans, NatIso.ofComponents_hom_app, NatIso.ofComponents_inv_app,
        Functor.toCatHom_toFunctor, Cat.Hom₂.id_app, Functor.whiskerLeft_app,
        Functor.whiskerRight_app, Functor.map_comp, Functor.map_id, Functor.comp_map,
        Functor.mapIso_hom, Functor.mapIso_inv, shrinkHoms_inverse_map_functor_map,
        Cat.Hom.comp_toFunctor, Cat.Hom.comp_map, Cat.Hom.id_map, Cat.eqToHom_app, eqToHom_refl,
        Category.id_comp, Category.comp_id]
      try dsimp [-ShrinkHoms.inverse_map, -ShrinkHoms.functor_map, -ShrinkHoms.inverse_obj,
        -ShrinkHoms.functor_obj]
      iterate 3 (try erw [NatIso.ofComponents_hom_app])
      iterate 3 (try erw [NatIso.ofComponents_inv_app])
      iterate 3 (try erw [Functor.mapIso_hom])
      iterate 3 (try erw [Functor.mapIso_inv])
      iterate 3 (try erw [Functor.comp_map])
      iterate 6 (try erw [shrinkHoms_inverse_map_functor_map])
      try simp only [Functor.map_comp, Functor.map_id, shrinkHoms_inverse_map_functor_map,
        Category.id_comp, Category.comp_id]
      exact (Cat.Hom.toNatIso (F.mapComp f g)).hom.naturality _))
  map₂_whisker_left := by
    intro a b c f g h η
    apply Cat.Hom₂.ext
    ext X
    apply (ShrinkHoms.inverse (F.obj c)).map_injective
    try simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.associator_hom_app, Cat.associator_inv_app, Cat.leftUnitor_hom_app,
      Cat.rightUnitor_hom_app, Cat.Hom.isoMk_hom, Cat.Hom.isoMk_inv,
      NatTrans.toCatHom₂_toNatTrans, NatIso.ofComponents_hom_app, NatIso.ofComponents_inv_app,
      Functor.toCatHom_toFunctor, Cat.Hom₂.id_app, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, Functor.map_comp, Functor.map_id, Functor.comp_map,
      Functor.mapIso_hom, Functor.mapIso_inv, shrinkHoms_inverse_map_functor_map,
      Cat.Hom.comp_toFunctor, Cat.Hom.comp_map, Cat.Hom.id_map, Cat.eqToHom_app, eqToHom_refl,
      Category.id_comp, Category.comp_id]
    try dsimp [-ShrinkHoms.inverse_map, -ShrinkHoms.functor_map, -ShrinkHoms.inverse_obj,
      -ShrinkHoms.functor_obj]
    iterate 3 (try erw [NatIso.ofComponents_hom_app])
    iterate 3 (try erw [NatIso.ofComponents_inv_app])
    iterate 3 (try erw [Functor.mapIso_hom])
    iterate 3 (try erw [Functor.mapIso_inv])
    iterate 3 (try erw [Functor.comp_map])
    iterate 6 (try erw [shrinkHoms_inverse_map_functor_map])
    try simp only [Functor.map_comp, Functor.map_id, shrinkHoms_inverse_map_functor_map,
      Category.id_comp, Category.comp_id]
    rw [F.map₂_whisker_left]
    rfl
  map₂_whisker_right := by
    intro a b c f g η h
    apply Cat.Hom₂.ext
    ext X
    apply (ShrinkHoms.inverse (F.obj c)).map_injective
    try simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.associator_hom_app, Cat.associator_inv_app, Cat.leftUnitor_hom_app,
      Cat.rightUnitor_hom_app, Cat.Hom.isoMk_hom, Cat.Hom.isoMk_inv,
      NatTrans.toCatHom₂_toNatTrans, NatIso.ofComponents_hom_app, NatIso.ofComponents_inv_app,
      Functor.toCatHom_toFunctor, Cat.Hom₂.id_app, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, Functor.map_comp, Functor.map_id, Functor.comp_map,
      Functor.mapIso_hom, Functor.mapIso_inv, shrinkHoms_inverse_map_functor_map,
      Cat.Hom.comp_toFunctor, Cat.Hom.comp_map, Cat.Hom.id_map, Cat.eqToHom_app, eqToHom_refl,
      Category.id_comp, Category.comp_id]
    try dsimp [-ShrinkHoms.inverse_map, -ShrinkHoms.functor_map, -ShrinkHoms.inverse_obj,
      -ShrinkHoms.functor_obj]
    iterate 3 (try erw [NatIso.ofComponents_hom_app])
    iterate 3 (try erw [NatIso.ofComponents_inv_app])
    iterate 3 (try erw [Functor.mapIso_hom])
    iterate 3 (try erw [Functor.mapIso_inv])
    iterate 3 (try erw [Functor.comp_map])
    iterate 6 (try erw [shrinkHoms_inverse_map_functor_map])
    try simp only [Functor.map_comp, Functor.map_id, shrinkHoms_inverse_map_functor_map,
      Category.id_comp, Category.comp_id]
    rw [F.map₂_whisker_right]
    rfl
  map₂_associator := by
    intro a b c d f g h
    apply Cat.Hom₂.ext
    ext X
    apply (ShrinkHoms.inverse (F.obj d)).map_injective
    try simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.associator_hom_app, Cat.associator_inv_app, Cat.leftUnitor_hom_app,
      Cat.rightUnitor_hom_app, Cat.Hom.isoMk_hom, Cat.Hom.isoMk_inv,
      NatTrans.toCatHom₂_toNatTrans, NatIso.ofComponents_hom_app, NatIso.ofComponents_inv_app,
      Functor.toCatHom_toFunctor, Cat.Hom₂.id_app, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, Functor.map_comp, Functor.map_id, Functor.comp_map,
      Functor.mapIso_hom, Functor.mapIso_inv, shrinkHoms_inverse_map_functor_map,
      Cat.Hom.comp_toFunctor, Cat.Hom.comp_map, Cat.Hom.id_map, Cat.eqToHom_app, eqToHom_refl,
      Category.id_comp, Category.comp_id]
    try dsimp [-ShrinkHoms.inverse_map, -ShrinkHoms.functor_map, -ShrinkHoms.inverse_obj,
      -ShrinkHoms.functor_obj]
    iterate 3 (try erw [NatIso.ofComponents_hom_app])
    iterate 3 (try erw [NatIso.ofComponents_inv_app])
    iterate 3 (try erw [Functor.mapIso_hom])
    iterate 3 (try erw [Functor.mapIso_inv])
    iterate 3 (try erw [Functor.comp_map])
    iterate 6 (try erw [shrinkHoms_inverse_map_functor_map])
    try simp only [Functor.map_comp, Functor.map_id, shrinkHoms_inverse_map_functor_map,
      Category.id_comp, Category.comp_id]
    rw [F.map₂_associator]
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.associator_hom_app, Cat.leftUnitor_hom_app, Cat.rightUnitor_hom_app, eqToHom_refl,
      Category.id_comp, Category.comp_id]
    rfl
  map₂_left_unitor := by
    intro a b f
    apply Cat.Hom₂.ext
    ext X
    apply (ShrinkHoms.inverse (F.obj b)).map_injective
    try simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.associator_hom_app, Cat.associator_inv_app, Cat.leftUnitor_hom_app,
      Cat.rightUnitor_hom_app, Cat.Hom.isoMk_hom, Cat.Hom.isoMk_inv,
      NatTrans.toCatHom₂_toNatTrans, NatIso.ofComponents_hom_app, NatIso.ofComponents_inv_app,
      Functor.toCatHom_toFunctor, Cat.Hom₂.id_app, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, Functor.map_comp, Functor.map_id, Functor.comp_map,
      Functor.mapIso_hom, Functor.mapIso_inv, shrinkHoms_inverse_map_functor_map,
      Cat.Hom.comp_toFunctor, Cat.Hom.comp_map, Cat.Hom.id_map, Cat.eqToHom_app, eqToHom_refl,
      Category.id_comp, Category.comp_id]
    try dsimp [-ShrinkHoms.inverse_map, -ShrinkHoms.functor_map, -ShrinkHoms.inverse_obj,
      -ShrinkHoms.functor_obj]
    iterate 3 (try erw [NatIso.ofComponents_hom_app])
    iterate 3 (try erw [NatIso.ofComponents_inv_app])
    iterate 3 (try erw [Functor.mapIso_hom])
    iterate 3 (try erw [Functor.mapIso_inv])
    iterate 3 (try erw [Functor.comp_map])
    iterate 6 (try erw [shrinkHoms_inverse_map_functor_map])
    try simp only [Functor.map_comp, Functor.map_id, shrinkHoms_inverse_map_functor_map,
      Category.id_comp, Category.comp_id]
    rw [F.map₂_left_unitor]
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.associator_hom_app, Cat.leftUnitor_hom_app, Cat.rightUnitor_hom_app, eqToHom_refl,
      Category.id_comp, Category.comp_id]
    rfl
  map₂_right_unitor := by
    intro a b f
    apply Cat.Hom₂.ext
    ext X
    apply (ShrinkHoms.inverse (F.obj b)).map_injective
    try simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.associator_hom_app, Cat.associator_inv_app, Cat.leftUnitor_hom_app,
      Cat.rightUnitor_hom_app, Cat.Hom.isoMk_hom, Cat.Hom.isoMk_inv,
      NatTrans.toCatHom₂_toNatTrans, NatIso.ofComponents_hom_app, NatIso.ofComponents_inv_app,
      Functor.toCatHom_toFunctor, Cat.Hom₂.id_app, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, Functor.map_comp, Functor.map_id, Functor.comp_map,
      Functor.mapIso_hom, Functor.mapIso_inv, shrinkHoms_inverse_map_functor_map,
      Cat.Hom.comp_toFunctor, Cat.Hom.comp_map, Cat.Hom.id_map, Cat.eqToHom_app, eqToHom_refl,
      Category.id_comp, Category.comp_id]
    try dsimp [-ShrinkHoms.inverse_map, -ShrinkHoms.functor_map, -ShrinkHoms.inverse_obj,
      -ShrinkHoms.functor_obj]
    iterate 3 (try erw [NatIso.ofComponents_hom_app])
    iterate 3 (try erw [NatIso.ofComponents_inv_app])
    iterate 3 (try erw [Functor.mapIso_hom])
    iterate 3 (try erw [Functor.mapIso_inv])
    iterate 3 (try erw [Functor.comp_map])
    iterate 6 (try erw [shrinkHoms_inverse_map_functor_map])
    try simp only [Functor.map_comp, Functor.map_id, shrinkHoms_inverse_map_functor_map,
      Category.id_comp, Category.comp_id]
    rw [F.map₂_right_unitor]
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.associator_hom_app, Cat.leftUnitor_hom_app, Cat.rightUnitor_hom_app, eqToHom_refl,
      Category.id_comp, Category.comp_id]
    rfl

end Stack

end HodgeAtoms
