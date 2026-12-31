module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.ulift_module_presheaf
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Modules.Presheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Ulift

public section

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- A large Zariski presheaf of modules that is a sheaf and pointwise lifted
from the small universe descends to a native module. -/
@[blueprint "smooth_scheme_direct_image_descends"]
theorem smoothSchemeDirectImageDescends (P : Scheme.{u})
    (F : PresheafOfModules.{u + 1} P.ringCatSheaf.obj)
    (hSheaf : ∃ Z : SheafOfModules.{u + 1} P.ringCatSheaf,
      Nonempty (Z.val ≅ F))
    (hSmall : ∀ U : P.Opens,
      ∃ S : ModuleCat.{u} (P.ringCatSheaf.obj.obj (op U)),
        Nonempty ((ModuleCat.uliftFunctor.{u + 1, u}
          (P.ringCatSheaf.obj.obj (op U))).obj S ≅ F.obj (op U))) :
    ∃ Ω : P.Modules,
      Nonempty (uliftModulePresheaf.{u + 1} P.ringCatSheaf.obj Ω.val ≅ F) := by
  obtain ⟨Z, ⟨isoZF⟩⟩ := hSheaf
  choose S hS using hSmall
  let e : ∀ U : P.Opens,
      (ModuleCat.uliftFunctor.{u + 1, u} (P.ringCatSheaf.obj.obj (op U))).obj (S U) ≅
        F.obj (op U) := fun U => Classical.choice (hS U)
  let ff : ∀ X : P.Opensᵒᵖ,
      (ModuleCat.uliftFunctor.{u + 1, u} (P.ringCatSheaf.obj.obj X)).FullyFaithful :=
    fun X => ModuleCat.fullyFaithfulUliftFunctor _
  let gmap : ∀ {X Y : P.Opensᵒᵖ} (f : X ⟶ Y),
      S X.unop ⟶ (ModuleCat.restrictScalars (P.ringCatSheaf.obj.map f).hom).obj (S Y.unop) :=
    fun {X Y} f => (ff X).preimage
      ((e X.unop).hom ≫ F.map f ≫
        (ModuleCat.restrictScalars (P.ringCatSheaf.obj.map f).hom).map (e Y.unop).inv)
  have hgmap : ∀ {X Y : P.Opensᵒᵖ} (f : X ⟶ Y),
      (ModuleCat.uliftFunctor.{u + 1, u} (P.ringCatSheaf.obj.obj X)).map (gmap f) =
      (e X.unop).hom ≫ F.map f ≫
        (ModuleCat.restrictScalars (P.ringCatSheaf.obj.map f).hom).map (e Y.unop).inv :=
    fun f => (ff _).map_preimage _
  let G : PresheafOfModules.{u} P.ringCatSheaf.obj :=
  { obj := fun X => S X.unop
    map := fun f => gmap f
    map_id := by
      intro X
      apply (ff X).homEquiv.injective
      simp only [CategoryTheory.Functor.FullyFaithful.homEquiv_apply]
      have hId : (ModuleCat.uliftFunctor.{u + 1, u}
            (P.ringCatSheaf.obj.obj X)).map
          ((ModuleCat.restrictScalarsId' (P.ringCatSheaf.obj.map (𝟙 X)).hom
            (congrArg RingCat.Hom.hom (P.ringCatSheaf.obj.map_id X))).inv.app
              (S X.unop)) =
          (ModuleCat.restrictScalarsId' (P.ringCatSheaf.obj.map (𝟙 X)).hom
            (congrArg RingCat.Hom.hom (P.ringCatSheaf.obj.map_id X))).inv.app
            ((ModuleCat.uliftFunctor.{u + 1, u}
              (P.ringCatSheaf.obj.obj X)).obj (S X.unop)) := rfl
      have hnat := (ModuleCat.restrictScalarsId'
        (P.ringCatSheaf.obj.map (𝟙 X)).hom
        (congrArg RingCat.Hom.hom (P.ringCatSheaf.obj.map_id X))).inv.naturality
        (e X.unop).hom
      simp only [CategoryTheory.Functor.id_obj, CategoryTheory.Functor.id_map] at hnat
      rw [hgmap, F.map_id, hId, ← CategoryTheory.Category.assoc, hnat]
      simp only [CategoryTheory.Category.assoc, ← CategoryTheory.Functor.map_comp,
        Iso.hom_inv_id, CategoryTheory.Functor.map_id, CategoryTheory.Category.comp_id]
    map_comp := by
      intro X Y Z f g
      apply (ff X).homEquiv.injective
      simp only [CategoryTheory.Functor.FullyFaithful.homEquiv_apply,
        CategoryTheory.Functor.map_comp]
      have hswap : (ModuleCat.uliftFunctor.{u + 1, u}
            (P.ringCatSheaf.obj.obj X)).map
          ((ModuleCat.restrictScalars (P.ringCatSheaf.obj.map f).hom).map (gmap g)) =
          (ModuleCat.restrictScalars (P.ringCatSheaf.obj.map f).hom).map
            ((ModuleCat.uliftFunctor.{u + 1, u}
              (P.ringCatSheaf.obj.obj Y)).map (gmap g)) := rfl
      have hcomp' : (ModuleCat.uliftFunctor.{u + 1, u}
            (P.ringCatSheaf.obj.obj X)).map
          ((ModuleCat.restrictScalarsComp' (P.ringCatSheaf.obj.map f).hom
            (P.ringCatSheaf.obj.map g).hom (P.ringCatSheaf.obj.map (f ≫ g)).hom
            (congrArg RingCat.Hom.hom (P.ringCatSheaf.obj.map_comp f g))).inv.app
              (S Z.unop)) =
          (ModuleCat.restrictScalarsComp' (P.ringCatSheaf.obj.map f).hom
            (P.ringCatSheaf.obj.map g).hom (P.ringCatSheaf.obj.map (f ≫ g)).hom
            (congrArg RingCat.Hom.hom (P.ringCatSheaf.obj.map_comp f g))).inv.app
            ((ModuleCat.uliftFunctor.{u + 1, u}
              (P.ringCatSheaf.obj.obj Z)).obj (S Z.unop)) := rfl
      have hnat := (ModuleCat.restrictScalarsComp'
        (P.ringCatSheaf.obj.map f).hom (P.ringCatSheaf.obj.map g).hom
        (P.ringCatSheaf.obj.map (f ≫ g)).hom
        (congrArg RingCat.Hom.hom (P.ringCatSheaf.obj.map_comp f g))).inv.naturality
        (e Z.unop).inv
      simp only [CategoryTheory.Functor.comp_map] at hnat
      rw [hgmap, hgmap f, hswap, hgmap g, hcomp', F.map_comp]
      simp only [CategoryTheory.Functor.map_comp, CategoryTheory.Category.assoc]
      rw [hnat]
      have hcancel : ∀ {W : ModuleCat.{u + 1} (P.ringCatSheaf.obj.obj X)}
          (k : (ModuleCat.restrictScalars (P.ringCatSheaf.obj.map f).hom).obj
              (F.obj (op Y.unop)) ⟶ W),
          (ModuleCat.restrictScalars (P.ringCatSheaf.obj.map f).hom).map
              (e Y.unop).inv ≫
            (ModuleCat.restrictScalars (P.ringCatSheaf.obj.map f).hom).map
              (e Y.unop).hom ≫ k = k := by
        intro W k
        simp only [← CategoryTheory.Category.assoc,
          ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
          CategoryTheory.Functor.map_id, CategoryTheory.Category.id_comp]
      rw [hcancel]
    }
  have hnatFinal : ∀ {X Y : P.Opensᵒᵖ} (f : X ⟶ Y),
      (HodgeAtoms.Stack.uliftModulePresheaf.{u + 1} P.ringCatSheaf.obj G).map f ≫
        (ModuleCat.restrictScalars (P.ringCatSheaf.obj.map f).hom).map (e Y.unop).hom =
      (e X.unop).hom ≫ F.map f := by
    intro X Y f
    have h1 : (HodgeAtoms.Stack.uliftModulePresheaf.{u + 1}
          P.ringCatSheaf.obj G).map f =
        (ModuleCat.uliftFunctor.{u + 1, u} (P.ringCatSheaf.obj.obj X)).map (gmap f) := rfl
    rw [h1, hgmap]
    simp only [CategoryTheory.Category.assoc, ← CategoryTheory.Functor.map_comp,
      Iso.inv_hom_id, CategoryTheory.Functor.map_id, CategoryTheory.Category.comp_id]
  let isoFG : HodgeAtoms.Stack.uliftModulePresheaf.{u + 1} P.ringCatSheaf.obj G ≅ F :=
    PresheafOfModules.isoMk (fun X => e X.unop) (fun {X Y} f => hnatFinal f)
  have hFsheaf : CategoryTheory.Presheaf.IsSheaf
      (Opens.grothendieckTopology ↥P) F.presheaf :=
    (CategoryTheory.Presheaf.isSheaf_of_iso_iff
      ((PresheafOfModules.toPresheaf _).mapIso isoZF)).mp Z.isSheaf
  have hUsheaf : CategoryTheory.Presheaf.IsSheaf
      (Opens.grothendieckTopology ↥P)
      (HodgeAtoms.Stack.uliftModulePresheaf.{u + 1} P.ringCatSheaf.obj G).presheaf :=
    (CategoryTheory.Presheaf.isSheaf_of_iso_iff
      ((PresheafOfModules.toPresheaf _).mapIso isoFG)).mpr hFsheaf
  have hGsheaf : CategoryTheory.Presheaf.IsSheaf
      (Opens.grothendieckTopology ↥P) G.presheaf := by
    apply (CategoryTheory.Presheaf.isSheaf_iff_isSheaf_comp
      (Opens.grothendieckTopology ↥P) _
      AddCommGrpCat.uliftFunctor.{u + 1, u}).mpr
    exact hUsheaf
  exact ⟨{ val := G, isSheaf := hGsheaf }, ⟨isoFG⟩⟩

end HodgeAtoms.Stack
