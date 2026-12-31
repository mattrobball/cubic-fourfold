module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.power_smooth
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_diagram_public.relativeCechAlgebraicSpaceModels
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom

public section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Limits
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option backward.isDefEq.respectTransparency false in
/-- For each level augmentation to `X`, every scheme base change is represented by an
algebraic space over the test scheme which has an étale scheme presentation whose
projection to that test scheme is smooth. -/
@[blueprint "HodgeAtoms.Stack.relativeCotangentAugmentation_stalkMap_flat"]
theorem relativeCotangentAugmentation_stalkMap_flat
    {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) (n : SemiSimplexCategoryᵒᵖ) :
    IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Smooth)
      (relativeCechSourceAugmentation hS f hf a n) := by
  classical
  let e := (relativeCechAlgebraicSpaceModels hS f hf a n).1.2
  let fst := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
    (f ≫ relativeCechPowerDiagonal (Fin (n.unop.len + 1)) S.toSchPseudofunctor)
    (relativeCechPowerHom (Fin (n.unop.len + 1)) a.map)
  have haug : relativeCechSourceAugmentation hS f hf a n = e.inv ≫ fst := rfl
  have hfst : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Smooth) fst := by
    have hH : IsGroupoidValued
        (((schemeStack a.U).toSchPseudofunctor).comp (catPower (Fin (n.unop.len + 1)))) := by
      intro T
      refine ⟨fun {x y} f => ⟨fun i => ⟨(f i).eq.symm⟩, ?_, ?_⟩⟩
      · funext i
        rfl
      · funext i
        rfl
    have hw : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Smooth)
        (relativeCechPowerHom (Fin (n.unop.len + 1)) a.map) :=
      relativeCechPowerHom_smooth a.map a.isSmooth
    have hgen : ∀ {F G H : SchPseudofunctor.{u}} {f : F.StrongTrans G}
        {w : H.StrongTrans G} {P : BaseHomProperty.{u}},
        IsGroupoidValued F → IsGroupoidValued H → IsRepresentableWith P w →
        IsRepresentableWith P (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f w) := by
      intro F G H f w P hF hH hw
      refine ⟨?_, hF, ?_⟩
      · dsimp [IsGroupoidValued]
        intro T
        refine ⟨fun {x y} k => ?_⟩
        have h₁ : IsIso k.fst := (hF T).all_isIso _
        have h₂ : IsIso k.snd := (hH T).all_isIso _
        exact CategoricalPullback.isIso_iff _ _ k |>.mpr ⟨h₁, h₂⟩
      · intro T t
        let tf : (schemeStack T).toSchPseudofunctor.StrongTrans G :=
          Pseudofunctor.StrongTrans.vcomp t f
        obtain ⟨R, hR⟩ := hw.2.2 T tf
        let πX' : (TauCeti.Stack.twoFiberProduct.{u + 1, u} f w).StrongTrans F :=
          TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f w
        let Φ (b : Scheme.{u}ᵒᵖ) :
            CategoricalPullback (w.app ⟨b⟩).toFunctor (tf.app ⟨b⟩).toFunctor ⥤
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
                          x.iso.hom ≫ (f.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map k.snd) := k.w
                      change (f.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map k.snd) ≫ y.iso.inv =
                        x.iso.inv ≫ (w.app ⟨b⟩).toFunctor.map k.fst
                      have hstep1 : x.iso.inv ≫ (x.iso.hom ≫
                          (f.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map k.snd)) ≫ y.iso.inv =
                          (f.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map k.snd) ≫ y.iso.inv := by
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
        have hEquiv : ∀ b, (Φ b).IsEquivalence := fun b => by
          have : (Φ b).Faithful := ⟨fun {x y} k l hkl => by
            apply CategoricalPullback.hom_ext
            · exact congrArg (fun m => m.fst.snd) hkl
            · exact congrArg (fun m => m.snd) hkl⟩
          have : (Φ b).Full := ⟨fun {x y} m => by
            have hm : m.fst.fst = (t.app ⟨b⟩).toFunctor.map m.snd := by
              have mw := m.w
              exact (Category.comp_id _).symm.trans (mw.trans (Category.id_comp _))
            refine ⟨⟨m.fst.snd, m.snd, ?_⟩, ?_⟩
            · have mw : (f.app ⟨b⟩).toFunctor.map m.fst.fst ≫ y.iso.inv =
                  x.iso.inv ≫ (w.app ⟨b⟩).toFunctor.map m.fst.snd := m.fst.w
              rw [hm] at mw
              change (w.app ⟨b⟩).toFunctor.map m.fst.snd ≫ y.iso.hom =
                x.iso.hom ≫ (f.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map m.snd)
              have hstep1 : x.iso.hom ≫ (x.iso.inv ≫ (w.app ⟨b⟩).toFunctor.map m.fst.snd) ≫ y.iso.hom =
                  (w.app ⟨b⟩).toFunctor.map m.fst.snd ≫ y.iso.hom := by
                rw [← Category.assoc, Iso.hom_inv_id_assoc]
              have hstep2 : x.iso.hom ≫
                  ((f.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map m.snd) ≫ y.iso.inv) ≫ y.iso.hom =
                  x.iso.hom ≫ (f.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map m.snd) := by
                rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
              rw [← hstep1, ← mw, hstep2]
            · apply CategoricalPullback.hom_ext
              · apply CategoricalPullback.hom_ext
                · exact hm.symm
                · rfl
              · rfl⟩
          have : (Φ b).EssSurj := ⟨fun z => by
            let x : CategoricalPullback (w.app ⟨b⟩).toFunctor (tf.app ⟨b⟩).toFunctor :=
              { fst := z.fst.snd
                snd := z.snd
                iso := z.fst.iso.symm ≪≫ (f.app ⟨b⟩).toFunctor.mapIso z.iso }
            refine ⟨x, ⟨CategoricalPullback.mkIso
              (CategoricalPullback.mkIso z.iso.symm (Iso.refl _) (by
                dsimp only [Φ, x, Iso.refl_hom, Iso.symm_hom, Iso.trans_symm,
                  Iso.trans_hom, Functor.mapIso_inv]
                rw [(w.app ⟨b⟩).toFunctor.map_id, Category.comp_id]
                rfl))
              (Iso.refl z.snd) (by
                change z.iso.inv ≫ z.iso.hom = 𝟙 _ ≫ (t.app ⟨b⟩).toFunctor.map (𝟙 z.snd)
                rw [Iso.inv_hom_id, (t.app ⟨b⟩).toFunctor.map_id, Category.id_comp])⟩⟩⟩
          exact {}
        have hnatΦ : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
            ((TauCeti.Stack.twoFiberProduct.{u + 1, u} w tf).map u.toLoc).toFunctor ⋙ Φ b' ≅
              Φ b ⋙ ((TauCeti.Stack.twoFiberProduct.{u + 1, u} πX' t).map u.toLoc).toFunctor := by
          intro b b' u
          refine NatIso.ofComponents (fun x => CategoricalPullback.mkIso
            (CategoricalPullback.mkIso
              ((Cat.Hom.toNatIso (t.naturality u.toLoc)).app x.snd)
              (Iso.refl _)
              (by
                have h1 := twoFibreProduct_map_obj_iso_hom.{u, u + 1} f w u ((Φ b).obj x).fst
                have h2 := twoFibreProduct_map_obj_iso_hom.{u, u + 1} w tf u x
                have hcomp := Pseudofunctor.StrongTrans.comp_naturality_hom_app t f u.toLoc x.snd
                have hinv := Cat.Hom.inv_hom_id_toNatTrans_app (tf.naturality u.toLoc) x.snd
                have hhom := Cat.Hom.hom_inv_id_toNatTrans_app (w.naturality u.toLoc) x.fst
                have hfun : (G.map u.toLoc).toFunctor.map x.iso.hom ≫
                    (G.map u.toLoc).toFunctor.map x.iso.inv = 𝟙 _ := by
                  rw [← (G.map u.toLoc).toFunctor.map_comp, Iso.hom_inv_id,
                    (G.map u.toLoc).toFunctor.map_id]
                change (f.app ⟨b'⟩).toFunctor.map ((t.naturality u.toLoc).hom.toNatTrans.app x.snd) ≫
                    (((TauCeti.Stack.twoFiberProduct.{u + 1, u} f w).map u.toLoc).toFunctor.obj ((Φ b).obj x).fst).iso.hom =
                  (((TauCeti.Stack.twoFiberProduct.{u + 1, u} w tf).map u.toLoc).toFunctor.obj x).iso.inv ≫
                    (w.app ⟨b'⟩).toFunctor.map (𝟙 _)
                rw [(w.app ⟨b'⟩).toFunctor.map_id]
                refine (Iso.eq_inv_comp _).2 ?_
                rw [h1, h2]
                simp only [Category.assoc]
                have hstep : (f.app ⟨b'⟩).toFunctor.map ((t.naturality u.toLoc).hom.toNatTrans.app x.snd) ≫
                    (f.naturality u.toLoc).hom.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj x.snd) =
                    (tf.naturality u.toLoc).hom.toNatTrans.app x.snd := hcomp.symm
                rw [← Category.assoc ((f.app ⟨b'⟩).toFunctor.map _), hstep, reassoc_of% hinv]
                dsimp only [Φ, Iso.symm_hom]
                rw [reassoc_of% hfun]
                exact hhom))
            (Iso.refl _)
            (by
              have h3 := twoFibreProduct_map_obj_iso_hom.{u, u + 1} πX' t u ((Φ b).obj x)
              have ht_inv := Cat.Hom.hom_inv_id_toNatTrans_app (t.naturality u.toLoc) x.snd
              dsimp only [Functor.comp_obj, Φ, Iso.refl_hom, Cat.Hom.toNatIso]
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
            equiv := fun b => R.equiv b ⋙ Φ b
            isEquivalence := fun b => by
              let := R.isEquivalence b
              let := hEquiv b
              exact Functor.isEquivalence_trans _ _
            naturality := fun {b b'} u =>
              (Functor.associator _ _ _).symm ≪≫
                Functor.isoWhiskerRight (R.naturality u) (Φ b') ≪≫
                Functor.associator _ _ _ ≪≫
                Functor.isoWhiskerLeft (R.equiv b) (hnatΦ u) ≪≫
                (Functor.associator _ _ _).symm }
        have htoBase : R'.toBase = R.toBase := by
          ext b x; rfl
        exact ⟨R', htoBase.symm ▸ hR⟩
    exact hgen X.isGroupoid hH hw
  have hfinal : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Smooth) (e.inv ≫ fst) := by
    have hsymm : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Smooth)
        (e.symm.hom.vcomp fst) := IsRepresentableWith.comp_equivalence e.symm hfst
    have hvec : e.symm.hom.vcomp fst = e.inv ≫ fst := rfl
    exact hvec.symm ▸ hsymm
  rw [haug]
  exact hfinal

end HodgeAtoms.Stack
