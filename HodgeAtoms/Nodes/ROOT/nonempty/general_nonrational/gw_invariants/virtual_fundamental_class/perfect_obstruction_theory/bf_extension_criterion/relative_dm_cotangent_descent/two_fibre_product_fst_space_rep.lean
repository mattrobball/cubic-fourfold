module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import TauCeti.CategoryTheory.Sites.Descent.TwoFiberProduct
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom

public section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Bicategory Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option backward.isDefEq.respectTransparency false in
/-- A space representing the pullback of `w` along `t ≫ f'` also represents the pullback along `t`
of the first projection of the 2-fibre product of `f'` and `w`, with the same map to the test
scheme. -/
theorem spaceRep_twoFiberProduct_fst {X' S' F' : StackInGroupoids.{u}}
    (f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor)
    (w : F'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor) {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor ⟶ X'.toSchPseudofunctor)
    (R : SpaceRep w (t ≫ f')) :
    ∃ (R' : SpaceRep (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' w) t)
      (h : R'.space = R.space), R'.toBase = eqToHom h ≫ R.toBase := by
  let Z : StackInGroupoids.{u} := twoFibreProductStack f' w
  let πX' : Z.toSchPseudofunctor ⟶ X'.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' w
  let F (b : Scheme.{u}ᵒᵖ) :
      CategoricalPullback (w.app ⟨b⟩).toFunctor ((t ≫ f').app ⟨b⟩).toFunctor ⥤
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
                have kw : (w.app ⟨b⟩).toFunctor.map k.fst ≫ y.iso.hom =
                    x.iso.hom ≫ (f'.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map k.snd) := k.w
                change (f'.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map k.snd) ≫ y.iso.inv =
                  x.iso.inv ≫ (w.app ⟨b⟩).toFunctor.map k.fst
                have hstep1 : x.iso.inv ≫ (x.iso.hom ≫
                    (f'.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map k.snd)) ≫ y.iso.inv =
                    (f'.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map k.snd) ≫ y.iso.inv := by
                  rw [← Category.assoc, Iso.inv_hom_id_assoc]
                have hstep2 : x.iso.inv ≫ ((w.app ⟨b⟩).toFunctor.map k.fst ≫ y.iso.hom) ≫ y.iso.inv =
                    x.iso.inv ≫ (w.app ⟨b⟩).toFunctor.map k.fst := by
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
  have hF : ∀ b, (F b).IsEquivalence := fun b => by
    have : (F b).Faithful := ⟨fun {x y} k l hkl => by
      apply CategoricalPullback.hom_ext
      · exact congrArg (fun m => m.fst.snd) hkl
      · exact congrArg (fun m => m.snd) hkl⟩
    have : (F b).Full := ⟨fun {x y} m => by
      have hm : m.fst.fst = (t.app ⟨b⟩).toFunctor.map m.snd := by
        have mw := m.w
        exact (Category.comp_id _).symm.trans (mw.trans (Category.id_comp _))
      refine ⟨⟨m.fst.snd, m.snd, ?_⟩, ?_⟩
      · have mw : (f'.app ⟨b⟩).toFunctor.map m.fst.fst ≫ y.iso.inv =
            x.iso.inv ≫ (w.app ⟨b⟩).toFunctor.map m.fst.snd := m.fst.w
        rw [hm] at mw
        change (w.app ⟨b⟩).toFunctor.map m.fst.snd ≫ y.iso.hom =
          x.iso.hom ≫ (f'.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map m.snd)
        have hstep1 : x.iso.hom ≫ (x.iso.inv ≫ (w.app ⟨b⟩).toFunctor.map m.fst.snd) ≫ y.iso.hom =
            (w.app ⟨b⟩).toFunctor.map m.fst.snd ≫ y.iso.hom := by
          rw [← Category.assoc, Iso.hom_inv_id_assoc]
        have hstep2 : x.iso.hom ≫
            ((f'.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map m.snd) ≫ y.iso.inv) ≫ y.iso.hom =
            x.iso.hom ≫ (f'.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map m.snd) := by
          rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        rw [← hstep1, ← mw, hstep2]
      · apply CategoricalPullback.hom_ext
        · apply CategoricalPullback.hom_ext
          · exact hm.symm
          · rfl
        · rfl⟩
    have : (F b).EssSurj := ⟨fun z => by
      let x : CategoricalPullback (w.app ⟨b⟩).toFunctor ((t ≫ f').app ⟨b⟩).toFunctor :=
        { fst := z.fst.snd
          snd := z.snd
          iso := z.fst.iso.symm ≪≫ (f'.app ⟨b⟩).toFunctor.mapIso z.iso }
      refine ⟨x, ⟨CategoricalPullback.mkIso
        (CategoricalPullback.mkIso z.iso.symm (Iso.refl _) (by
          dsimp only [F, x, Iso.refl_hom, Iso.symm_hom, Iso.trans_symm,
            Iso.trans_hom, Functor.mapIso_inv]
          rw [(w.app ⟨b⟩).toFunctor.map_id, Category.comp_id]
          rfl))
        (Iso.refl z.snd) (by
          change z.iso.inv ≫ z.iso.hom = 𝟙 _ ≫ (t.app ⟨b⟩).toFunctor.map (𝟙 z.snd)
          rw [Iso.inv_hom_id, (t.app ⟨b⟩).toFunctor.map_id, Category.id_comp])⟩⟩⟩
    exact {}
  have hnatF : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
      ((TauCeti.Stack.twoFiberProduct.{u + 1, u} w (t ≫ f')).map u.toLoc).toFunctor ⋙ F b' ≅
        F b ⋙ ((TauCeti.Stack.twoFiberProduct.{u + 1, u} πX' t).map u.toLoc).toFunctor := by
    intro b b' u
    refine NatIso.ofComponents (fun x => CategoricalPullback.mkIso
      (CategoricalPullback.mkIso
        ((Cat.Hom.toNatIso (t.naturality u.toLoc)).app x.snd)
        (Iso.refl _)
        (by
          have h1 := twoFibreProduct_map_obj_iso_hom.{u, u + 1} f' w u ((F b).obj x).fst
          have h2 := twoFibreProduct_map_obj_iso_hom.{u, u + 1} w (t ≫ f') u x
          have hcomp := Pseudofunctor.StrongTrans.comp_naturality_hom_app t f' u.toLoc x.snd
          have hinv := Cat.Hom.inv_hom_id_toNatTrans_app ((t ≫ f').naturality u.toLoc) x.snd
          have hhom := Cat.Hom.hom_inv_id_toNatTrans_app (w.naturality u.toLoc) x.fst
          have hfun : (S'.toSchPseudofunctor.map u.toLoc).toFunctor.map x.iso.hom ≫
              (S'.toSchPseudofunctor.map u.toLoc).toFunctor.map x.iso.inv = 𝟙 _ := by
            rw [← (S'.toSchPseudofunctor.map u.toLoc).toFunctor.map_comp, Iso.hom_inv_id,
              (S'.toSchPseudofunctor.map u.toLoc).toFunctor.map_id]
          change (f'.app ⟨b'⟩).toFunctor.map ((t.naturality u.toLoc).hom.toNatTrans.app x.snd) ≫
              (((TauCeti.Stack.twoFiberProduct.{u + 1, u} f' w).map u.toLoc).toFunctor.obj ((F b).obj x).fst).iso.hom =
            (((TauCeti.Stack.twoFiberProduct.{u + 1, u} w (t ≫ f')).map u.toLoc).toFunctor.obj x).iso.inv ≫
              (w.app ⟨b'⟩).toFunctor.map (𝟙 _)
          rw [(w.app ⟨b'⟩).toFunctor.map_id]
          refine (Iso.eq_inv_comp _).2 ?_
          rw [h1, h2]
          simp only [Category.assoc]
          have hstep : (f'.app ⟨b'⟩).toFunctor.map ((t.naturality u.toLoc).hom.toNatTrans.app x.snd) ≫
              (f'.naturality u.toLoc).hom.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj x.snd) =
              ((t ≫ f').naturality u.toLoc).hom.toNatTrans.app x.snd := hcomp.symm
          rw [← Category.assoc ((f'.app ⟨b'⟩).toFunctor.map _), hstep, reassoc_of% hinv]
          dsimp only [F, Iso.symm_hom]
          rw [reassoc_of% hfun]
          exact hhom))
      (Iso.refl _)
      (by
        have h3 := twoFibreProduct_map_obj_iso_hom.{u, u + 1} πX' t u ((F b).obj x)
        have ht_inv := Cat.Hom.hom_inv_id_toNatTrans_app (t.naturality u.toLoc) x.snd
        dsimp only [Functor.comp_obj, F, Iso.refl_hom, Cat.Hom.toNatIso]
        rw [h3, (t.app ⟨b'⟩).toFunctor.map_id, Category.id_comp]
        change (t.naturality u.toLoc).hom.toNatTrans.app x.snd ≫
            𝟙 _ ≫ (X'.toSchPseudofunctor.map u.toLoc).toFunctor.map (𝟙 _) ≫
            (t.naturality u.toLoc).inv.toNatTrans.app x.snd = 𝟙 _
        rw [(X'.toSchPseudofunctor.map u.toLoc).toFunctor.map_id]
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
      equiv := fun b => R.equiv b ⋙ F b
      isEquivalence := fun b => by
        let := R.isEquivalence b
        let := hF b
        exact Functor.isEquivalence_trans _ _
      naturality := fun {b b'} u =>
        (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (R.naturality u) (F b') ≪≫
          Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft (R.equiv b) (hnatF u) ≪≫
          (Functor.associator _ _ _).symm }
  have h : R'.toBase = R.toBase := by
    ext b x; rfl
  exact ⟨R', rfl, h.trans (Category.id_comp _).symm⟩

end HodgeAtoms.Stack
