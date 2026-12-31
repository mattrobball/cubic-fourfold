module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.groupoid_valued
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.groupoid
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProduct_universal

public section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Bicategory Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false in
/-- The first projection of a 2-fibre product inherits representability with property `P` from the
second morphism of the cospan. -/
@[blueprint "def.stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with"]
lemma twoFiberProductFst_isRepresentableWith_gen {F H G : SchPseudofunctor.{u}}
    (α : F ⟶ H) (β : G ⟶ H) (hF : IsGroupoidValued F) (hG : IsGroupoidValued G)
    {P : BaseHomProperty.{u}} (hβ : IsRepresentableWith P β) :
    IsRepresentableWith P (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} α β) := by
  let πX' : TauCeti.Stack.twoFiberProduct.{u + 1, u} α β ⟶ F :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} α β
  refine ⟨fun T => twoFibreProduct_isGroupoid.{u, u + 1, u, u + 1}
    (C := AlgebraicGeometry.Scheme.{u}) α β hF hG T, hF, ?_⟩
  intro T t
  obtain ⟨R, hR⟩ := hβ.2.2 T (t ≫ α)
  let Ffun (b : Scheme.{u}ᵒᵖ) :
      CategoricalPullback (β.app ⟨b⟩).toFunctor ((t ≫ α).app ⟨b⟩).toFunctor ⥤
        CategoricalPullback (πX'.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
    { obj := fun x =>
        { fst :=
            { fst := (t.app ⟨b⟩).toFunctor.obj x.snd
              snd := x.fst
              iso := x.iso.symm }
          snd := x.snd
          iso := Iso.refl _ }
      map := fun {x y} k =>
        { fst :=
            { fst := (t.app ⟨b⟩).toFunctor.map k.snd
              snd := k.fst
              w := by
                have kw : (β.app ⟨b⟩).toFunctor.map k.fst ≫ y.iso.hom =
                    x.iso.hom ≫ (α.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map k.snd) := k.w
                change (α.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map k.snd) ≫ y.iso.inv =
                  x.iso.inv ≫ (β.app ⟨b⟩).toFunctor.map k.fst
                have hstep1 : x.iso.inv ≫ (x.iso.hom ≫
                    (α.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map k.snd)) ≫ y.iso.inv =
                    (α.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map k.snd) ≫ y.iso.inv := by
                  rw [← Category.assoc, Iso.inv_hom_id_assoc]
                have hstep2 : x.iso.inv ≫ ((β.app ⟨b⟩).toFunctor.map k.fst ≫ y.iso.hom) ≫ y.iso.inv =
                    x.iso.inv ≫ (β.app ⟨b⟩).toFunctor.map k.fst := by
                  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
                rw [← hstep1, ← kw, hstep2] }
          snd := k.snd
          w := (Category.comp_id _).trans (Category.id_comp _).symm }
      map_id := fun x => by
        apply CategoricalPullback.hom_ext
        · apply CategoricalPullback.hom_ext
          · exact (t.app ⟨b⟩).toFunctor.map_id x.snd
          · rfl
        · rfl
      map_comp := fun k l => by
        apply CategoricalPullback.hom_ext
        · apply CategoricalPullback.hom_ext
          · exact (t.app ⟨b⟩).toFunctor.map_comp k.snd l.snd
          · rfl
        · rfl }
  have hF : ∀ b, (Ffun b).IsEquivalence := fun b => by
    have : (Ffun b).Faithful := ⟨fun {x y} k l hkl => by
      apply CategoricalPullback.hom_ext
      · exact congrArg (fun m => m.fst.snd) hkl
      · exact congrArg (fun m => m.snd) hkl⟩
    have : (Ffun b).Full := ⟨fun {x y} m => by
      have hm : m.fst.fst = (t.app ⟨b⟩).toFunctor.map m.snd := by
        have mw := m.w
        exact (Category.comp_id _).symm.trans (mw.trans (Category.id_comp _))
      refine ⟨⟨m.fst.snd, m.snd, ?_⟩, ?_⟩
      · have mw : (α.app ⟨b⟩).toFunctor.map m.fst.fst ≫ y.iso.inv =
            x.iso.inv ≫ (β.app ⟨b⟩).toFunctor.map m.fst.snd := m.fst.w
        rw [hm] at mw
        change (β.app ⟨b⟩).toFunctor.map m.fst.snd ≫ y.iso.hom =
          x.iso.hom ≫ (α.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map m.snd)
        have hstep1 : x.iso.hom ≫ (x.iso.inv ≫ (β.app ⟨b⟩).toFunctor.map m.fst.snd) ≫ y.iso.hom =
            (β.app ⟨b⟩).toFunctor.map m.fst.snd ≫ y.iso.hom := by
          rw [← Category.assoc, Iso.hom_inv_id_assoc]
        have hstep2 : x.iso.hom ≫
            ((α.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map m.snd) ≫ y.iso.inv) ≫ y.iso.hom =
            x.iso.hom ≫ (α.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map m.snd) := by
          rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        rw [← hstep1, ← mw, hstep2]
      · apply CategoricalPullback.hom_ext
        · apply CategoricalPullback.hom_ext
          · exact hm.symm
          · rfl
        · rfl⟩
    have : (Ffun b).EssSurj := ⟨fun z => by
      let x : CategoricalPullback (β.app ⟨b⟩).toFunctor ((t ≫ α).app ⟨b⟩).toFunctor :=
        { fst := z.fst.snd
          snd := z.snd
          iso := z.fst.iso.symm ≪≫ (α.app ⟨b⟩).toFunctor.mapIso z.iso }
      refine ⟨x, ⟨CategoricalPullback.mkIso
        (CategoricalPullback.mkIso z.iso.symm (Iso.refl _) (by
          dsimp only [Ffun, x, Iso.refl_hom, Iso.symm_hom, Iso.trans_symm,
            Iso.trans_hom, Functor.mapIso_inv]
          rw [(β.app ⟨b⟩).toFunctor.map_id, Category.comp_id]
          rfl))
        (Iso.refl z.snd) (by
          change z.iso.inv ≫ z.iso.hom = 𝟙 _ ≫ (t.app ⟨b⟩).toFunctor.map (𝟙 z.snd)
          rw [Iso.inv_hom_id, (t.app ⟨b⟩).toFunctor.map_id, Category.id_comp])⟩⟩⟩
    exact {}
  have hnatF : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
      ((TauCeti.Stack.twoFiberProduct.{u + 1, u} β (t ≫ α)).map u.toLoc).toFunctor ⋙ Ffun b' ≅
        Ffun b ⋙ ((TauCeti.Stack.twoFiberProduct.{u + 1, u} πX' t).map u.toLoc).toFunctor := by
    intro b b' u
    refine NatIso.ofComponents (fun x => CategoricalPullback.mkIso
      (CategoricalPullback.mkIso
        ((Cat.Hom.toNatIso (t.naturality u.toLoc)).app x.snd)
        (Iso.refl _)
        (by
          have h1 := twoFibreProduct_map_obj_iso_hom.{u, u + 1} α β u ((Ffun b).obj x).fst
          have h2 := twoFibreProduct_map_obj_iso_hom.{u, u + 1} β (t ≫ α) u x
          have hcomp := Pseudofunctor.StrongTrans.comp_naturality_hom_app t α u.toLoc x.snd
          have hinv := Cat.Hom.inv_hom_id_toNatTrans_app ((t ≫ α).naturality u.toLoc) x.snd
          have hhom := Cat.Hom.hom_inv_id_toNatTrans_app (β.naturality u.toLoc) x.fst
          have hfun : (H.map u.toLoc).toFunctor.map x.iso.hom ≫
              (H.map u.toLoc).toFunctor.map x.iso.inv = 𝟙 _ := by
            rw [← (H.map u.toLoc).toFunctor.map_comp, Iso.hom_inv_id,
              (H.map u.toLoc).toFunctor.map_id]
          change (α.app ⟨b'⟩).toFunctor.map ((t.naturality u.toLoc).hom.toNatTrans.app x.snd) ≫
              (((TauCeti.Stack.twoFiberProduct.{u + 1, u} α β).map u.toLoc).toFunctor.obj ((Ffun b).obj x).fst).iso.hom =
            (((TauCeti.Stack.twoFiberProduct.{u + 1, u} β (t ≫ α)).map u.toLoc).toFunctor.obj x).iso.inv ≫
              (β.app ⟨b'⟩).toFunctor.map (𝟙 _)
          rw [(β.app ⟨b'⟩).toFunctor.map_id]
          refine (Iso.eq_inv_comp _).2 ?_
          rw [h1, h2]
          simp only [Category.assoc]
          have hstep : (α.app ⟨b'⟩).toFunctor.map ((t.naturality u.toLoc).hom.toNatTrans.app x.snd) ≫
              (α.naturality u.toLoc).hom.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj x.snd) =
              ((t ≫ α).naturality u.toLoc).hom.toNatTrans.app x.snd := hcomp.symm
          rw [← Category.assoc ((α.app ⟨b'⟩).toFunctor.map _), hstep, reassoc_of% hinv]
          dsimp only [Ffun, Iso.symm_hom]
          rw [reassoc_of% hfun]
          exact hhom))
      (Iso.refl _)
      (by
        have h3 := twoFibreProduct_map_obj_iso_hom.{u, u + 1} πX' t u ((Ffun b).obj x)
        have ht_inv := Cat.Hom.hom_inv_id_toNatTrans_app (t.naturality u.toLoc) x.snd
        dsimp only [Functor.comp_obj, Ffun, Iso.refl_hom, Cat.Hom.toNatIso]
        rw [h3, (t.app ⟨b'⟩).toFunctor.map_id, Category.id_comp]
        change (t.naturality u.toLoc).hom.toNatTrans.app x.snd ≫
            𝟙 _ ≫ (F.map u.toLoc).toFunctor.map (𝟙 _) ≫
            (t.naturality u.toLoc).inv.toNatTrans.app x.snd = 𝟙 _
        rw [(F.map u.toLoc).toFunctor.map_id]
        exact (congrArg (_ ≫ ·) ((Category.id_comp _).trans (Category.id_comp _))).trans ht_inv)) ?_
    intro x y k
    apply CategoricalPullback.hom_ext
    · apply CategoricalPullback.hom_ext
      · exact (t.naturality u.toLoc).hom.toNatTrans.naturality k.snd
      · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
  let R' : SpaceRep πX' t :=
    { space := R.space
      isAlgebraicSpace := R.isAlgebraicSpace
      equiv := fun b => R.equiv b ⋙ Ffun b
      isEquivalence := fun b => by
        let := R.isEquivalence b
        let := hF b
        exact Functor.isEquivalence_trans _ _
      naturality := fun {b b'} u =>
        (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (R.naturality u) (Ffun b') ≪≫
          Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft (R.equiv b) (hnatF u) ≪≫
          (Functor.associator _ _ _).symm }
  have htoBase : R'.toBase = R.toBase := by
    ext b x; rfl
  exact ⟨R', htoBase.symm ▸ hR⟩

end HodgeAtoms.Stack
