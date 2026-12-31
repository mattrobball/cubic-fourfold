module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram_exists.refinement

public section

open CategoryTheory CategoryTheory.Functor Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

universe u v w z

namespace HodgeAtoms

private theorem eqToHom_symm_comp_toFunctor {C D : Cat.{w, z}} (h : C = D) :
    (eqToHom h.symm).toFunctor ⋙ (eqToHom h).toFunctor = 𝟭 D := by
  subst h; rfl

private theorem heq_eqToHom_conj {C : Type*} [Category C] {a a' b b' : C} (ha : a' = a)
    (hb : b = b') {f : a ⟶ b} : HEq (eqToHom ha ≫ f ≫ eqToHom hb) f := by
  subst ha hb; simp

private theorem functor_comp_toCatHom {C D E' : Cat.{w, z}} (F' : ↥C ⥤ ↥D) (G' : ↥D ⥤ ↥E') :
    (F' ⋙ G').toCatHom = F'.toCatHom ≫ G'.toCatHom := by
  apply Cat.ext
  simp

private theorem eqToHom_obj_eqToHom_symm_obj {C D : Cat.{w, z}} (h : C = D) (z : ↥D) :
    (eqToHom h).toFunctor.obj ((eqToHom h.symm).toFunctor.obj z) = z := by
  subst h; rfl

private theorem heq_comp_eqToHom {C : Type*} [Category C] {a b b' : C} (hb : b = b') {f : a ⟶ b} :
    HEq (f ≫ eqToHom hb) f := by
  subst hb; rw [eqToHom_refl]; exact heq_of_eq (Category.comp_id f)

variable {B : Type u} [Category.{v} B]
  {F G : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{w, z}} {E : B → Cat.{w, z}}

/-- A strong transformation out of a pseudofunctor whose fibres and restriction functors are
strictly given by `E` and `r`, assembled from functors `ev` into the fibres of `G` and
naturality isomorphisms `nu` satisfying the unit and composition laws on components. -/
theorem strictStrongTrans_exists
    (hE : ∀ U : B, F.obj ⟨op U⟩ = E U)
    (r : ∀ {V U : B} (f : V ⟶ U), ↥(E U) ⥤ ↥(E V))
    (hR : ∀ {V U : B} (f : V ⟶ U), HEq (F.map ⟨f.op⟩) (r f).toCatHom)
    (hI : ∀ U : B, ∃ h, (F.mapId ⟨op U⟩).hom = eqToHom h)
    (hC : ∀ {W V U : B} (f : V ⟶ U) (g : W ⟶ V),
      ∃ h, (F.mapComp ⟨f.op⟩ ⟨g.op⟩).hom = eqToHom h)
    (ev : ∀ U : B, ↥(E U) ⥤ ↥(G.obj ⟨op U⟩))
    (nu : ∀ {V U : B} (f : V ⟶ U),
      (r f ⋙ ev V) ≅ (ev U ⋙ (G.map ⟨f.op⟩).toFunctor))
    (nu_id : ∀ (U : B) (y : ↥(E U)) (hr : (r (𝟙 U)).obj y = y),
      (nu (𝟙 U)).hom.app y ≫ (G.mapId ⟨op U⟩).hom.toNatTrans.app ((ev U).obj y)
        = eqToHom (congrArg (ev U).obj hr))
    (nu_comp : ∀ {W V U : B} (f : V ⟶ U) (g : W ⟶ V) (y : ↥(E U))
      (hr : (r (g ≫ f)).obj y = (r f ⋙ r g).obj y),
      (nu (g ≫ f)).hom.app y ≫ (G.mapComp ⟨f.op⟩ ⟨g.op⟩).hom.toNatTrans.app ((ev U).obj y)
        = (ev W).map (eqToHom hr) ≫ (nu g).hom.app ((r f).obj y)
          ≫ (G.map ⟨g.op⟩).toFunctor.map ((nu f).hom.app y)) :
    ∃ s : Pseudofunctor.StrongTrans F G,
      (∀ U : B, (eqToHom (hE U).symm).toFunctor ⋙ (s.app ⟨op U⟩).toFunctor = ev U) ∧
      (∀ {V U : B} (f : V ⟶ U) (x : ↥(F.obj ⟨op U⟩)),
        HEq ((s.naturality ⟨f.op⟩).inv.toNatTrans.app x)
          ((nu f).inv.app ((eqToHom (hE U)).toFunctor.obj x))) := by
  have hcat_id : ∀ U : B, (r (𝟙 U)).toCatHom = 𝟙 (E U) := by
    intro U
    obtain ⟨h1, -⟩ := hI U
    have h1' : F.map ⟨(𝟙 U).op⟩ = 𝟙 (F.obj ⟨op U⟩) := h1
    have e := cat_eq_of_heq (hE U).symm (hE U).symm (hR (𝟙 U)).symm
    rw [e, h1']
    simp
  have hr_id : ∀ U : B, r (𝟙 U) = 𝟭 ↥(E U) := by
    intro U
    have h := congrArg Cat.Hom.toFunctor (hcat_id U)
    simpa using h
  have hcat_comp : ∀ {W V U : B} (f : V ⟶ U) (g : W ⟶ V),
      (r (g ≫ f)).toCatHom = (r f).toCatHom ≫ (r g).toCatHom := by
    intro W V U f g
    obtain ⟨hc, -⟩ := hC f g
    have hc' : F.map ⟨(g ≫ f).op⟩ = F.map ⟨f.op⟩ ≫ F.map ⟨g.op⟩ := hc
    have e0 := cat_eq_of_heq (hE U).symm (hE W).symm (hR (g ≫ f)).symm
    have e1 := cat_eq_of_heq (hE U).symm (hE V).symm (hR f).symm
    have e2 := cat_eq_of_heq (hE V).symm (hE W).symm (hR g).symm
    have key : eqToHom (hE U).symm ≫ (F.map ⟨f.op⟩ ≫ F.map ⟨g.op⟩)
        ≫ eqToHom ((hE W).symm).symm
        = (eqToHom (hE U).symm ≫ F.map ⟨f.op⟩ ≫ eqToHom ((hE V).symm).symm)
          ≫ (eqToHom (hE V).symm ≫ F.map ⟨g.op⟩ ≫ eqToHom ((hE W).symm).symm) := by
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [e0, hc', key, ← e1, ← e2]
  have hr_comp : ∀ {W V U : B} (f : V ⟶ U) (g : W ⟶ V), r (g ≫ f) = r f ⋙ r g := by
    intro W V U f g
    have h := congrArg Cat.Hom.toFunctor (hcat_comp f g)
    simpa using h
  have natEq : ∀ {V U : B} (f : V ⟶ U),
      F.map ⟨f.op⟩ ≫ (eqToHom (hE V) ≫ (ev V).toCatHom)
        = eqToHom (hE U) ≫ (r f ⋙ ev V).toCatHom := by
    intro V U f
    rw [cat_eq_of_heq (hE U) (hE V) (hR f)]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      functor_comp_toCatHom]
  have natEq' : ∀ {V U : B} (f : V ⟶ U),
      (eqToHom (hE U) ≫ (ev U).toCatHom) ≫ G.map ⟨f.op⟩
        = eqToHom (hE U) ≫ (ev U ⋙ (G.map ⟨f.op⟩).toFunctor).toCatHom := by
    intro V U f
    rw [Category.assoc]
    rfl
  refine ⟨{ app := fun a => eqToHom (hE a.as.unop) ≫ (ev a.as.unop).toCatHom
            naturality := fun {a b} f =>
              eqToIso (natEq f.as.unop) ≪≫ Bicategory.whiskerLeftIso _
                (Cat.Hom.isoMk (nu f.as.unop)) ≪≫ (eqToIso (natEq' f.as.unop)).symm
            naturality_naturality := ?_
            naturality_id := ?_
            naturality_comp := ?_ }, ?_, ?_⟩
  · intro a b f g η
    obtain rfl := CategoryTheory.obj_ext_of_isDiscrete η
    obtain rfl : η = 𝟙 f := Subsingleton.elim _ _
    rw [F.map₂_id, G.map₂_id, Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id,
      Category.id_comp, Category.comp_id]
  · intro a
    obtain ⟨⟨U⟩⟩ := a
    obtain ⟨h1, e1⟩ := hI U
    erw [e1]
    apply Cat.Hom₂.ext
    ext x
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.associator_hom_app, Cat.associator_inv_app, Cat.leftUnitor_hom_app,
      Cat.rightUnitor_hom_app, Cat.Hom.isoMk_hom, Cat.Hom.isoMk_inv,
      NatTrans.toCatHom₂_toNatTrans, Functor.toCatHom_toFunctor, Cat.Hom.comp_toFunctor,
      Cat.Hom.comp_map, Cat.Hom.id_map, Cat.eqToHom_app, eqToHom_refl, Category.id_comp,
      Category.comp_id, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, eqToIso.hom, eqToIso.inv, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerLeftIso_inv,
      Bicategory.whiskerLeft_eqToHom, Bicategory.eqToHom_whiskerRight,
      Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso, eqToHom_trans,
      eqToHom_map, Category.assoc]
    erw [nu_id U _ (Functor.congr_obj (hr_id U) _)]
    rw [eqToHom_trans]
  · intro a b c f g
    obtain ⟨⟨U⟩⟩ := a
    obtain ⟨⟨V⟩⟩ := b
    obtain ⟨⟨W⟩⟩ := c
    obtain ⟨f⟩ := f
    obtain ⟨g⟩ := g
    obtain ⟨h1, e1⟩ := hC f.unop g.unop
    erw [e1]
    apply Cat.Hom₂.ext
    ext x
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.associator_hom_app, Cat.associator_inv_app, Cat.leftUnitor_hom_app,
      Cat.rightUnitor_hom_app, Cat.Hom.isoMk_hom, Cat.Hom.isoMk_inv,
      NatTrans.toCatHom₂_toNatTrans, Functor.toCatHom_toFunctor, Cat.Hom.comp_toFunctor,
      Cat.Hom.comp_map, Cat.Hom.id_map, Cat.eqToHom_app, eqToHom_refl, Category.id_comp,
      Category.comp_id, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, eqToIso.hom, eqToIso.inv, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerLeftIso_inv,
      Bicategory.whiskerLeft_eqToHom, Bicategory.eqToHom_whiskerRight,
      Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso, eqToHom_trans,
      eqToHom_map, Category.assoc]
    erw [nu_comp f.unop g.unop _ (Functor.congr_obj (hr_comp f.unop g.unop) _)]
    simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id]
    have h2 : (r f.unop).obj ((eqToHom (hE U)).toFunctor.obj x)
        = (eqToHom (hE V)).toFunctor.obj ((F.map ⟨f⟩).toFunctor.obj x) := by
      have e := cat_eq_of_heq (hE U) (hE V) (hR f.unop)
      have eo := Functor.congr_obj (congrArg Cat.Hom.toFunctor e) x
      simp only [Cat.Hom.comp_toFunctor, Functor.comp_obj, Functor.toCatHom_toFunctor] at eo
      show (r f.unop).obj ((eqToHom (hE U)).toFunctor.obj x)
          = (eqToHom (hE V)).toFunctor.obj ((F.map ⟨f.unop.op⟩).toFunctor.obj x)
      rw [eo]
      exact (eqToHom_obj_eqToHom_symm_obj (hE V)
        ((r f.unop).obj ((eqToHom (hE U)).toFunctor.obj x))).symm
    have hnu := (nu g.unop).hom.naturality (eqToHom h2.symm)
    simp only [Functor.comp_map, eqToHom_map] at hnu
    have hnu' : (nu g.unop).hom.app ((eqToHom (hE V)).toFunctor.obj ((F.map ⟨f⟩).toFunctor.obj x))
          ≫ (eqToHom (congrArg (G.map ⟨g⟩).toFunctor.obj (congrArg (ev V).obj h2.symm))
            ≫ (G.map ⟨g⟩).toFunctor.map ((nu f.unop).hom.app ((eqToHom (hE U)).toFunctor.obj x)))
        = eqToHom (congrArg (ev W).obj (congrArg (r g.unop).obj h2.symm))
          ≫ ((nu g.unop).hom.app ((r f.unop).obj ((eqToHom (hE U)).toFunctor.obj x))
            ≫ (G.map ⟨g⟩).toFunctor.map ((nu f.unop).hom.app ((eqToHom (hE U)).toFunctor.obj x))) := by
      rw [← Category.assoc]
      erw [← hnu]
      rw [Category.assoc]
    simp only [hnu']
    simp only [← Category.assoc, eqToHom_trans]
    rfl
  · intro U
    show (eqToHom (hE U).symm).toFunctor ⋙ (eqToHom (hE U) ≫ (ev U).toCatHom).toFunctor = ev U
    rw [Cat.Hom.comp_toFunctor, ← Functor.assoc, eqToHom_symm_comp_toFunctor, Functor.id_comp,
      Functor.toCatHom_toFunctor]
  · intro V U f x
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.Hom.isoMk_inv,
      NatTrans.toCatHom₂_toNatTrans, Functor.toCatHom_toFunctor, Cat.Hom.comp_toFunctor,
      Cat.Hom.comp_map, Cat.eqToHom_app, Iso.trans_inv, Iso.symm_inv, eqToIso.hom, eqToIso.inv,
      Bicategory.whiskerLeftIso_inv, Quiver.Hom.unop_op]
    have hb : (r f ⋙ ev V).obj ((eqToHom (hE U)).toFunctor.obj x)
        = ((F.map ⟨f.op⟩ ≫ (eqToHom (hE V) ≫ (ev V).toCatHom)).toFunctor).obj x := by
      have e := cat_eq_of_heq (hE U) (hE V) (hR f)
      have eo := Functor.congr_obj (congrArg Cat.Hom.toFunctor e) x
      simp only [Cat.Hom.comp_toFunctor, Functor.comp_obj, Functor.toCatHom_toFunctor] at eo
      show (ev V).obj ((r f).obj ((eqToHom (hE U)).toFunctor.obj x))
          = (ev V).obj ((eqToHom (hE V)).toFunctor.obj ((F.map ⟨f.op⟩).toFunctor.obj x))
      rw [eo]
      congr 1
      exact (eqToHom_obj_eqToHom_symm_obj (hE V)
        ((r f).obj ((eqToHom (hE U)).toFunctor.obj x))).symm
    rw [Category.assoc]
    exact (eqToHom_comp_heq _ _).trans (heq_comp_eqToHom hb)

end HodgeAtoms
