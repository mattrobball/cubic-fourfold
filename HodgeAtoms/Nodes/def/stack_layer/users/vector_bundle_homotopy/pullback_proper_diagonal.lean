module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products_public.twoFibreProductMapComp_app
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products_public.twoFibreProductMapId_app

/-!
# Proper diagonal under base change of proper morphisms

Third condition of the base-change stability of proper morphisms of Deligne–Mumford stacks:
the second projection `X ×_Y Y' ⟶ Y'` admits a relative diagonal `X ×_Y Y' ⟶ (X ×_Y Y')
×_{Y'} (X ×_Y Y')` which is proper in the sense of `IsProperStack`. This is the third of four
children of `def.stack_layer.users.vector_bundle_homotopy.pullback_proper`.
-/

@[expose] public section

open CategoryTheory Bicategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

universe v u' v'

set_option backward.isDefEq.respectTransparency false in
/-- The componentwise diagonal of a strong transformation into its 2-fibre product with itself. -/
private noncomputable def pullbackDiag {C : Type u} [Category.{v} C]
    {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', max u' v'}} (f : F ⟶ G) :
    F ⟶ TauCeti.Stack.twoFiberProduct.{u', v'} f f :=
  let appF (b : LocallyDiscrete Cᵒᵖ) :
      F.obj b ⥤ Limits.CategoricalPullback (f.app b).toFunctor (f.app b).toFunctor :=
    { obj x := ⟨x, x, Iso.refl _⟩
      map φ := ⟨φ, φ, (Category.comp_id _).trans (Category.id_comp _).symm⟩
      map_id _ := by apply Limits.CategoricalPullback.hom_ext <;> rfl
      map_comp _ _ := by apply Limits.CategoricalPullback.hom_ext <;> rfl }
  { app b := (appF b).toCatHom
    naturality {a b} u := Cat.Hom.isoMk (NatIso.ofComponents
      (fun x => Limits.CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
        change (f.app b).toFunctor.map (𝟙 _) ≫
            (((TauCeti.Stack.twoFiberProduct.{u', v'} f f).map u).toFunctor.obj
              ((appF a).obj x)).iso.hom =
          𝟙 _ ≫ (f.app b).toFunctor.map (𝟙 _)
        erw [twoFibreProduct_map_obj_iso_hom.{v', u'} f f u.as ((appF a).obj x)]
        simp [appF, Cat.Hom.hom_inv_id_toNatTrans_app]
        rfl))
      (fun _ => by
        apply Limits.CategoricalPullback.hom_ext <;>
          exact (Category.comp_id _).trans (Category.id_comp _).symm))
    naturality_naturality {a b u v} η := by
      obtain rfl : u = v := LocallyDiscrete.eq_of_hom η
      obtain rfl : η = 𝟙 _ := Subsingleton.elim _ _
      simp only [PrelaxFunctor.map₂_id]
      ext x
      apply Limits.CategoricalPullback.hom_ext
      · change 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _; simp
      · change 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _; simp
    naturality_id a := by
      ext x
      apply Limits.CategoricalPullback.hom_ext
      · simp [TauCeti.Stack.twoFiberProduct]
        rw [Pseudofunctor.mapId'_eq_mapId]
        rfl
      · simp [TauCeti.Stack.twoFiberProduct]
        rw [Pseudofunctor.mapId'_eq_mapId]
        rfl
    naturality_comp {a b c} u v := by
      ext x
      apply Limits.CategoricalPullback.hom_ext
      · simp [TauCeti.Stack.twoFiberProduct]
        rw [Pseudofunctor.mapComp'_eq_mapComp]
        erw [Category.comp_id]
        rfl
      · simp [TauCeti.Stack.twoFiberProduct]
        rw [Pseudofunctor.mapComp'_eq_mapComp]
        erw [Category.comp_id]
        rfl }

set_option backward.isDefEq.respectTransparency false in
/-- The comparison morphism `(X ×_Y Y') ×_{Y'} (X ×_Y Y') ⟶ X ×_Y X` induced by the first
projection `X ×_Y Y' ⟶ X`. -/
private noncomputable def pullbackDiagSquareMap {B : Scheme.{u}} {X Y Y' : StackOver B}
    (p : StackOver.Hom X Y) (g : StackOver.Hom Y' Y) :
    TauCeti.Stack.twoFiberProduct.{u + 1, u} (StackOver.twoFibreProductSnd p g).left
        (StackOver.twoFibreProductSnd p g).left ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p.left p.left :=
  let X' : StackInGroupoids.{u} := (StackOver.twoFibreProduct p g).X
  let p' : X'.toSchPseudofunctor ⟶ Y'.X.toSchPseudofunctor :=
    (StackOver.twoFibreProductSnd p g).left
  let appF (b : LocallyDiscrete Scheme.{u}ᵒᵖ) :
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} p' p').obj b ⥤ (TauCeti.Stack.twoFiberProduct.{u + 1, u} p.left p.left).obj b :=
    { obj w :=
        { fst := w.fst.fst
          snd := w.snd.fst
          iso := w.fst.iso ≪≫ (g.left.app b).toFunctor.mapIso w.iso ≪≫ w.snd.iso.symm }
      map {w₁ w₂} k :=
        { fst := k.fst.fst
          snd := k.snd.fst
          w := by
            have hfst : (p.left.app b).toFunctor.map k.fst.fst ≫ w₂.fst.iso.hom =
                w₁.fst.iso.hom ≫ (g.left.app b).toFunctor.map k.fst.snd := k.fst.w
            have hsnd : (p.left.app b).toFunctor.map k.snd.fst ≫ w₂.snd.iso.hom =
                w₁.snd.iso.hom ≫ (g.left.app b).toFunctor.map k.snd.snd := k.snd.w
            have hsnd' : (g.left.app b).toFunctor.map k.snd.snd ≫ w₂.snd.iso.inv =
                w₁.snd.iso.inv ≫ (p.left.app b).toFunctor.map k.snd.fst := by
              calc (g.left.app b).toFunctor.map k.snd.snd ≫ w₂.snd.iso.inv
                  = w₁.snd.iso.inv ≫ (w₁.snd.iso.hom ≫ (g.left.app b).toFunctor.map k.snd.snd) ≫
                      w₂.snd.iso.inv := by
                    rw [← Category.assoc, Iso.inv_hom_id_assoc]
                _ = w₁.snd.iso.inv ≫ ((p.left.app b).toFunctor.map k.snd.fst ≫ w₂.snd.iso.hom) ≫
                      w₂.snd.iso.inv := by rw [← hsnd]
                _ = w₁.snd.iso.inv ≫ (p.left.app b).toFunctor.map k.snd.fst := by
                    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
            have hw : k.fst.snd ≫ w₂.iso.hom = w₁.iso.hom ≫ k.snd.snd := k.w
            change (p.left.app b).toFunctor.map k.fst.fst ≫
                (w₂.fst.iso.hom ≫ (g.left.app b).toFunctor.map w₂.iso.hom ≫ w₂.snd.iso.inv) =
              (w₁.fst.iso.hom ≫ (g.left.app b).toFunctor.map w₁.iso.hom ≫ w₁.snd.iso.inv) ≫
                (p.left.app b).toFunctor.map k.snd.fst
            rw [← Category.assoc, hfst, Category.assoc, Category.assoc,
              ← Category.assoc ((g.left.app b).toFunctor.map k.fst.snd),
              ← CategoryTheory.Functor.map_comp, hw, CategoryTheory.Functor.map_comp,
              Category.assoc, hsnd']
            simp only [Category.assoc] }
      map_id _ := by apply Limits.CategoricalPullback.hom_ext <;> rfl
      map_comp _ _ := by apply Limits.CategoricalPullback.hom_ext <;> rfl }
  { app b := (appF b).toCatHom
    naturality {a b} u := Cat.Hom.isoMk (NatIso.ofComponents
      (fun w => Limits.CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
        change (p.left.app b).toFunctor.map (𝟙 _) ≫
            (((TauCeti.Stack.twoFiberProduct.{u + 1, u} p.left p.left).map u).toFunctor.obj ((appF a).obj w)).iso.hom =
          ((appF b).obj (((TauCeti.Stack.twoFiberProduct.{u + 1, u} p' p').map u).toFunctor.obj w)).iso.hom ≫
            (p.left.app b).toFunctor.map (𝟙 _)
        erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
          Category.id_comp, Category.comp_id]
        have h_pp := twoFibreProduct_map_obj_iso_hom.{u, u + 1} p.left p.left u.as ((appF a).obj w)
        have h_fst := twoFibreProduct_map_obj_iso_hom.{u, u + 1} p.left g.left u.as w.fst
        have h_snd := twoFibreProduct_map_obj_iso_hom.{u, u + 1} p.left g.left u.as w.snd
        have h_w := twoFibreProduct_map_obj_iso_hom.{u, u + 1} p' p' u.as w
        have h_snd_inv :
            (((TauCeti.Stack.twoFiberProduct.{u + 1, u} p.left g.left).map u).toFunctor.obj w.snd).iso.inv =
            (g.left.naturality u).hom.toNatTrans.app w.snd.snd ≫
              (Y.X.toSchPseudofunctor.map u).toFunctor.map w.snd.iso.inv ≫
              (p.left.naturality u).inv.toNatTrans.app w.snd.fst := by
          apply (cancel_epi
            (((TauCeti.Stack.twoFiberProduct.{u + 1, u} p.left g.left).map u).toFunctor.obj w.snd).iso.hom).1
          rw [Iso.hom_inv_id]
          erw [h_snd]
          simp only [Category.assoc]
          erw [← Category.assoc ((g.left.naturality u).inv.toNatTrans.app w.snd.snd),
            Cat.Hom.inv_hom_id_toNatTrans_app, Category.id_comp,
            ← Category.assoc ((Y.X.toSchPseudofunctor.map u).toFunctor.map w.snd.iso.hom),
            ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
            Category.id_comp]
          exact (Cat.Hom.hom_inv_id_toNatTrans_app (p.left.naturality u) w.snd.fst).symm
        have h_gnat :
            (g.left.app b).toFunctor.map ((Y'.X.toSchPseudofunctor.map u).toFunctor.map w.iso.hom) ≫
              (g.left.naturality u).hom.toNatTrans.app w.snd.snd =
            (g.left.naturality u).hom.toNatTrans.app w.fst.snd ≫
              (Y.X.toSchPseudofunctor.map u).toFunctor.map ((g.left.app a).toFunctor.map w.iso.hom) :=
          (Cat.Hom.toNatIso (g.left.naturality u)).hom.naturality w.iso.hom
        have h_w' : (((TauCeti.Stack.twoFiberProduct.{u + 1, u} p' p').map u).toFunctor.obj w).iso.hom =
            (Y'.X.toSchPseudofunctor.map u).toFunctor.map w.iso.hom := by
          erw [h_w, Category.id_comp, Category.comp_id]; rfl
        erw [h_pp]
        change (p.left.naturality u).hom.toNatTrans.app w.fst.fst ≫
            (Y.X.toSchPseudofunctor.map u).toFunctor.map
              (w.fst.iso.hom ≫ (g.left.app a).toFunctor.map w.iso.hom ≫ w.snd.iso.inv) ≫
            (p.left.naturality u).inv.toNatTrans.app w.snd.fst =
          (((TauCeti.Stack.twoFiberProduct.{u + 1, u} p.left g.left).map u).toFunctor.obj w.fst).iso.hom ≫
            (g.left.app b).toFunctor.map (((TauCeti.Stack.twoFiberProduct.{u + 1, u} p' p').map u).toFunctor.obj w).iso.hom ≫
            (((TauCeti.Stack.twoFiberProduct.{u + 1, u} p.left g.left).map u).toFunctor.obj w.snd).iso.inv
        erw [h_fst, h_w', h_snd_inv]
        simp only [CategoryTheory.Functor.map_comp, Category.assoc]
        rw [← Category.assoc ((g.left.app b).toFunctor.map _), h_gnat]
        simp only [Category.assoc]
        erw [← Category.assoc ((g.left.naturality u).inv.toNatTrans.app w.fst.snd),
          Cat.Hom.inv_hom_id_toNatTrans_app, Category.id_comp]; rfl))
      (fun _ => by
        apply Limits.CategoricalPullback.hom_ext <;>
          exact (Category.comp_id _).trans (Category.id_comp _).symm))
    naturality_naturality {a b u v} η := by
      obtain rfl : u = v := LocallyDiscrete.eq_of_hom η
      obtain rfl : η = 𝟙 _ := Subsingleton.elim _ _
      simp only [PrelaxFunctor.map₂_id]
      ext w
      apply Limits.CategoricalPullback.hom_ext
      · change 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _; simp
      · change 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _; simp
    naturality_id a := by
      ext w
      apply Limits.CategoricalPullback.hom_ext
      · change 𝟙 _ ≫ ((twoFibreProductMapId.{u, u + 1} p.left p.left a.as).hom.app ((appF a).obj w)).fst =
          ((twoFibreProductMapId.{u, u + 1} p' p' a.as).hom.app w).fst.fst ≫ 𝟙 _ ≫ 𝟙 _
        rw [(twoFibreProductMapId_app.{u, u + 1} p.left p.left a.as ((appF a).obj w)).1,
          (twoFibreProductMapId_app.{u, u + 1} p' p' a.as w).1]
        erw [(twoFibreProductMapId_app.{u, u + 1} p.left g.left a.as w.fst).1]
        simp only [Category.id_comp, Category.comp_id]; rfl
      · change 𝟙 _ ≫ ((twoFibreProductMapId.{u, u + 1} p.left p.left a.as).hom.app ((appF a).obj w)).snd =
          ((twoFibreProductMapId.{u, u + 1} p' p' a.as).hom.app w).snd.fst ≫ 𝟙 _ ≫ 𝟙 _
        rw [(twoFibreProductMapId_app.{u, u + 1} p.left p.left a.as ((appF a).obj w)).2.1,
          (twoFibreProductMapId_app.{u, u + 1} p' p' a.as w).2.1]
        erw [(twoFibreProductMapId_app.{u, u + 1} p.left g.left a.as w.snd).1]
        simp only [Category.id_comp, Category.comp_id]; rfl
    naturality_comp {a b c} u v := by
      ext w
      apply Limits.CategoricalPullback.hom_ext
      · change 𝟙 _ ≫ ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} p.left p.left u.as v.as (u.as ≫ v.as) rfl).hom.app ((appF a).obj w)).fst =
          ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} p' p' u.as v.as (u.as ≫ v.as) rfl).hom.app w).fst.fst ≫
            𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ (X.X.toSchPseudofunctor.map v).toFunctor.map (𝟙 _) ≫ 𝟙 _
        rw [(twoFibreProductMapComp_app.{u, u + 1} p.left p.left u.as v.as ((appF a).obj w)).1,
          (twoFibreProductMapComp_app.{u, u + 1} p' p' u.as v.as w).1]
        erw [(twoFibreProductMapComp_app.{u, u + 1} p.left g.left u.as v.as w.fst).1,
          CategoryTheory.Functor.map_id]
        simp only [Category.id_comp, Category.comp_id]
        erw [Category.comp_id]
      · change 𝟙 _ ≫ ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} p.left p.left u.as v.as (u.as ≫ v.as) rfl).hom.app ((appF a).obj w)).snd =
          ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} p' p' u.as v.as (u.as ≫ v.as) rfl).hom.app w).snd.fst ≫
            𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ (X.X.toSchPseudofunctor.map v).toFunctor.map (𝟙 _) ≫ 𝟙 _
        rw [(twoFibreProductMapComp_app.{u, u + 1} p.left p.left u.as v.as ((appF a).obj w)).2.1,
          (twoFibreProductMapComp_app.{u, u + 1} p' p' u.as v.as w).2.1]
        erw [(twoFibreProductMapComp_app.{u, u + 1} p.left g.left u.as v.as w.snd).1,
          CategoryTheory.Functor.map_id]
        simp only [Category.id_comp, Category.comp_id]
        erw [Category.comp_id] }

set_option backward.isDefEq.respectTransparency false in
/-- Fibrewise comparison functor from `X ×_{X ×_Y X} h_T` to `X' ×_{X' ×_{Y'} X'} h_T`.
The inputs `eA_p` and `eB_p` are invertible modifications from the composites of `δ_p` with the
first and second projections to the identity, respectively. The explicit hypothesis `hcoh_p`
requires their compatibility with the commutation modification after postcomposition by `p`. -/
private noncomputable def pullbackDiagFiberFunctor {B : Scheme.{u}} {X Y Y' : StackOver B}
    (p : StackOver.Hom X Y) (g : StackOver.Hom Y' Y)
    (δ_p : X.X.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} p.left p.left)
    (eA_p : δ_p ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left p.left ≅ 𝟙 X.X.toSchPseudofunctor)
    (eB_p : δ_p ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left p.left ≅ 𝟙 X.X.toSchPseudofunctor)
    (hcoh_p : eA_p.hom ▷ p.left =
      (α_ δ_p (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left p.left) p.left).hom ≫
      δ_p ◁ (twoFibreProductComm.{u, u + 1} p.left p.left).hom ≫
      (α_ δ_p (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left p.left) p.left).inv ≫
      eB_p.hom ▷ p.left)
    {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} (StackOver.twoFibreProductSnd p g).left
        (StackOver.twoFibreProductSnd p g).left))
    (b : Scheme.{u}ᵒᵖ) :
    Limits.CategoricalPullback (δ_p.app ⟨b⟩).toFunctor
        ((t.vcomp (pullbackDiagSquareMap p g)).app ⟨b⟩).toFunctor ⥤
      Limits.CategoricalPullback
        ((pullbackDiag.{u + 1, u, u + 1, u} (C := Scheme.{u})
          (StackOver.twoFibreProductSnd p g).left).app ⟨b⟩).toFunctor
        (t.app ⟨b⟩).toFunctor where
  obj z :=
    { fst := ((t.app ⟨b⟩).toFunctor.obj z.snd).fst
      snd := z.snd
      iso := Limits.CategoricalPullback.mkIso (Iso.refl _)
        (Limits.CategoricalPullback.mkIso
          { hom := z.iso.inv.fst ≫ (eA_p.hom.as.app ⟨b⟩).toNatTrans.app z.fst ≫
              (eB_p.inv.as.app ⟨b⟩).toNatTrans.app z.fst ≫ z.iso.hom.snd
            inv := z.iso.inv.snd ≫ (eB_p.hom.as.app ⟨b⟩).toNatTrans.app z.fst ≫
              (eA_p.inv.as.app ⟨b⟩).toNatTrans.app z.fst ≫ z.iso.hom.fst
            hom_inv_id := by
              have hA_hi : (eA_p.hom.as.app ⟨b⟩).toNatTrans.app z.fst ≫
                  (eA_p.inv.as.app ⟨b⟩).toNatTrans.app z.fst = 𝟙 _ :=
                congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app z.fst) eA_p.hom_inv_id
              have hB_ih : (eB_p.inv.as.app ⟨b⟩).toNatTrans.app z.fst ≫
                  (eB_p.hom.as.app ⟨b⟩).toNatTrans.app z.fst = 𝟙 _ :=
                congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app z.fst) eB_p.inv_hom_id
              simp only [Category.assoc]
              rw [← Category.assoc z.iso.hom.snd,
                show z.iso.hom.snd ≫ z.iso.inv.snd = 𝟙 _ from
                  congrArg Limits.CategoricalPullback.Hom.snd z.iso.hom_inv_id,
                Category.id_comp, ← Category.assoc ((eB_p.inv.as.app ⟨b⟩).toNatTrans.app z.fst),
                hB_ih, Category.id_comp,
                ← Category.assoc ((eA_p.hom.as.app ⟨b⟩).toNatTrans.app z.fst),
                hA_hi, Category.id_comp]
              exact congrArg Limits.CategoricalPullback.Hom.fst z.iso.inv_hom_id
            inv_hom_id := by
              have hA_ih : (eA_p.inv.as.app ⟨b⟩).toNatTrans.app z.fst ≫
                  (eA_p.hom.as.app ⟨b⟩).toNatTrans.app z.fst = 𝟙 _ :=
                congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app z.fst) eA_p.inv_hom_id
              have hB_hi : (eB_p.hom.as.app ⟨b⟩).toNatTrans.app z.fst ≫
                  (eB_p.inv.as.app ⟨b⟩).toNatTrans.app z.fst = 𝟙 _ :=
                congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app z.fst) eB_p.hom_inv_id
              simp only [Category.assoc]
              rw [← Category.assoc z.iso.hom.fst,
                show z.iso.hom.fst ≫ z.iso.inv.fst = 𝟙 _ from
                  congrArg Limits.CategoricalPullback.Hom.fst z.iso.hom_inv_id,
                Category.id_comp, ← Category.assoc ((eA_p.inv.as.app ⟨b⟩).toNatTrans.app z.fst),
                hA_ih, Category.id_comp,
                ← Category.assoc ((eB_p.hom.as.app ⟨b⟩).toNatTrans.app z.fst),
                hB_hi, Category.id_comp]
              exact congrArg Limits.CategoricalPullback.Hom.snd z.iso.inv_hom_id }
          ((t.app ⟨b⟩).toFunctor.obj z.snd).iso
          (by
            set w := (t.app ⟨b⟩).toFunctor.obj z.snd
            have hcoh_pt : (p.left.app ⟨b⟩).toFunctor.map
                ((eA_p.hom.as.app ⟨b⟩).toNatTrans.app z.fst) =
                ((δ_p.app ⟨b⟩).toFunctor.obj z.fst).iso.hom ≫
                  (p.left.app ⟨b⟩).toFunctor.map ((eB_p.hom.as.app ⟨b⟩).toNatTrans.app z.fst) := by
              have h := congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app z.fst) hcoh_p
              simpa [twoFibreProductComm, TauCeti.Stack.twoFiberProduct.fst, TauCeti.Stack.twoFiberProduct.snd] using h
            have hB_hi : (eB_p.hom.as.app ⟨b⟩).toNatTrans.app z.fst ≫
                (eB_p.inv.as.app ⟨b⟩).toNatTrans.app z.fst = 𝟙 _ :=
              congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app z.fst) eB_p.hom_inv_id
            have hzw : (p.left.app ⟨b⟩).toFunctor.map z.iso.hom.fst ≫
                (w.fst.iso.hom ≫ (g.left.app ⟨b⟩).toFunctor.map w.iso.hom ≫ w.snd.iso.inv) =
                ((δ_p.app ⟨b⟩).toFunctor.obj z.fst).iso.hom ≫
                  (p.left.app ⟨b⟩).toFunctor.map z.iso.hom.snd := z.iso.hom.w
            have hδ_iso : ((δ_p.app ⟨b⟩).toFunctor.obj z.fst).iso.hom =
                (p.left.app ⟨b⟩).toFunctor.map ((eA_p.hom.as.app ⟨b⟩).toNatTrans.app z.fst) ≫
                  (p.left.app ⟨b⟩).toFunctor.map ((eB_p.inv.as.app ⟨b⟩).toNatTrans.app z.fst) := by
              rw [hcoh_pt, Category.assoc, ← CategoryTheory.Functor.map_comp, hB_hi]
              erw [CategoryTheory.Functor.map_id, Category.comp_id]
            have hfst_ih : z.iso.inv.fst ≫ z.iso.hom.fst = 𝟙 _ :=
              congrArg Limits.CategoricalPullback.Hom.fst z.iso.inv_hom_id
            change (p.left.app ⟨b⟩).toFunctor.map
                (z.iso.inv.fst ≫ (eA_p.hom.as.app ⟨b⟩).toNatTrans.app z.fst ≫
                  (eB_p.inv.as.app ⟨b⟩).toNatTrans.app z.fst ≫ z.iso.hom.snd) ≫
                w.snd.iso.hom =
              w.fst.iso.hom ≫ (g.left.app ⟨b⟩).toFunctor.map w.iso.hom
            simp only [CategoryTheory.Functor.map_comp, Category.assoc]
            rw [← Category.assoc ((p.left.app ⟨b⟩).toFunctor.map ((eA_p.hom.as.app ⟨b⟩).toNatTrans.app z.fst)),
              ← hδ_iso, ← Category.assoc (((δ_p.app ⟨b⟩).toFunctor.obj z.fst).iso.hom), ← hzw]
            simp only [← Category.assoc]
            rw [← CategoryTheory.Functor.map_comp, hfst_ih, CategoryTheory.Functor.map_id,
              Category.id_comp, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]))
        (by
          change 𝟙 _ ≫ ((t.app ⟨b⟩).toFunctor.obj z.snd).iso.hom =
            𝟙 _ ≫ ((t.app ⟨b⟩).toFunctor.obj z.snd).iso.hom
          rfl) }
  map {z₁ z₂} k :=
    { fst := ((t.app ⟨b⟩).toFunctor.map k.snd).fst
      snd := k.snd
      w := by
        apply Limits.CategoricalPullback.hom_ext
        · exact (Category.comp_id _).trans (Category.id_comp _).symm
        · apply Limits.CategoricalPullback.hom_ext
          · have hk_fst : ((δ_p.app ⟨b⟩).toFunctor.map k.fst).fst ≫ z₂.iso.hom.fst =
                z₁.iso.hom.fst ≫ ((t.app ⟨b⟩).toFunctor.map k.snd).fst.fst :=
              congrArg Limits.CategoricalPullback.Hom.fst k.w
            have hk_snd : ((δ_p.app ⟨b⟩).toFunctor.map k.fst).snd ≫ z₂.iso.hom.snd =
                z₁.iso.hom.snd ≫ ((t.app ⟨b⟩).toFunctor.map k.snd).snd.fst :=
              congrArg Limits.CategoricalPullback.Hom.snd k.w
            have heA_nat : ((δ_p.app ⟨b⟩).toFunctor.map k.fst).fst ≫
                (eA_p.hom.as.app ⟨b⟩).toNatTrans.app z₂.fst =
                (eA_p.hom.as.app ⟨b⟩).toNatTrans.app z₁.fst ≫ k.fst :=
              (eA_p.hom.as.app ⟨b⟩).toNatTrans.naturality k.fst
            have heB_nat : k.fst ≫ (eB_p.inv.as.app ⟨b⟩).toNatTrans.app z₂.fst =
                (eB_p.inv.as.app ⟨b⟩).toNatTrans.app z₁.fst ≫
                  ((δ_p.app ⟨b⟩).toFunctor.map k.fst).snd :=
              (eB_p.inv.as.app ⟨b⟩).toNatTrans.naturality k.fst
            have hz1_ih : z₁.iso.inv.fst ≫ z₁.iso.hom.fst = 𝟙 _ :=
              congrArg Limits.CategoricalPullback.Hom.fst z₁.iso.inv_hom_id
            have hz2_hi : z₂.iso.hom.fst ≫ z₂.iso.inv.fst = 𝟙 _ :=
              congrArg Limits.CategoricalPullback.Hom.fst z₂.iso.hom_inv_id
            change ((t.app ⟨b⟩).toFunctor.map k.snd).fst.fst ≫
                (z₂.iso.inv.fst ≫ (eA_p.hom.as.app ⟨b⟩).toNatTrans.app z₂.fst ≫
                  (eB_p.inv.as.app ⟨b⟩).toNatTrans.app z₂.fst ≫ z₂.iso.hom.snd) =
              (z₁.iso.inv.fst ≫ (eA_p.hom.as.app ⟨b⟩).toNatTrans.app z₁.fst ≫
                (eB_p.inv.as.app ⟨b⟩).toNatTrans.app z₁.fst ≫ z₁.iso.hom.snd) ≫
                ((t.app ⟨b⟩).toFunctor.map k.snd).snd.fst
            calc ((t.app ⟨b⟩).toFunctor.map k.snd).fst.fst ≫
                  (z₂.iso.inv.fst ≫ (eA_p.hom.as.app ⟨b⟩).toNatTrans.app z₂.fst ≫
                    (eB_p.inv.as.app ⟨b⟩).toNatTrans.app z₂.fst ≫ z₂.iso.hom.snd)
                = z₁.iso.inv.fst ≫ (z₁.iso.hom.fst ≫ ((t.app ⟨b⟩).toFunctor.map k.snd).fst.fst) ≫
                    z₂.iso.inv.fst ≫ (eA_p.hom.as.app ⟨b⟩).toNatTrans.app z₂.fst ≫
                    (eB_p.inv.as.app ⟨b⟩).toNatTrans.app z₂.fst ≫ z₂.iso.hom.snd := by
                  symm
                  rw [← Category.assoc z₁.iso.inv.fst, ← Category.assoc z₁.iso.inv.fst]
                  erw [hz1_ih, Category.id_comp]
              _ = z₁.iso.inv.fst ≫ (((δ_p.app ⟨b⟩).toFunctor.map k.fst).fst ≫ z₂.iso.hom.fst) ≫
                    z₂.iso.inv.fst ≫ (eA_p.hom.as.app ⟨b⟩).toNatTrans.app z₂.fst ≫
                    (eB_p.inv.as.app ⟨b⟩).toNatTrans.app z₂.fst ≫ z₂.iso.hom.snd := by
                  rw [← hk_fst]
              _ = z₁.iso.inv.fst ≫ (((δ_p.app ⟨b⟩).toFunctor.map k.fst).fst ≫
                    (eA_p.hom.as.app ⟨b⟩).toNatTrans.app z₂.fst) ≫
                    (eB_p.inv.as.app ⟨b⟩).toNatTrans.app z₂.fst ≫ z₂.iso.hom.snd := by
                  simp only [Category.assoc]
                  rw [← Category.assoc z₂.iso.hom.fst, hz2_hi, Category.id_comp]
              _ = z₁.iso.inv.fst ≫ (eA_p.hom.as.app ⟨b⟩).toNatTrans.app z₁.fst ≫
                    (k.fst ≫ (eB_p.inv.as.app ⟨b⟩).toNatTrans.app z₂.fst) ≫ z₂.iso.hom.snd := by
                  rw [heA_nat]; simp only [Category.assoc]
              _ = z₁.iso.inv.fst ≫ (eA_p.hom.as.app ⟨b⟩).toNatTrans.app z₁.fst ≫
                    (eB_p.inv.as.app ⟨b⟩).toNatTrans.app z₁.fst ≫
                    (((δ_p.app ⟨b⟩).toFunctor.map k.fst).snd ≫ z₂.iso.hom.snd) := by
                  rw [heB_nat]; simp only [Category.assoc]
              _ = _ := by
                  rw [hk_snd]; simp only [Category.assoc]
          · exact ((t.app ⟨b⟩).toFunctor.map k.snd).w }
  map_id z := by
    apply Limits.CategoricalPullback.hom_ext
    · exact congrArg (fun m => m.fst) ((t.app ⟨b⟩).toFunctor.map_id z.snd)
    · rfl
  map_comp k l := by
    apply Limits.CategoricalPullback.hom_ext
    · exact congrArg (fun m => m.fst) ((t.app ⟨b⟩).toFunctor.map_comp k.snd l.snd)
    · rfl

set_option backward.isDefEq.respectTransparency false in
/-- The fibrewise comparison functor `pullbackDiagFiberFunctor` is an equivalence of categories. -/
private lemma pullbackDiagFiberFunctor_isEquivalence {B : Scheme.{u}} {X Y Y' : StackOver B}
    (p : StackOver.Hom X Y) (g : StackOver.Hom Y' Y)
    (δ_p : X.X.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} p.left p.left)
    (eA_p : δ_p ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left p.left ≅ 𝟙 X.X.toSchPseudofunctor)
    (eB_p : δ_p ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left p.left ≅ 𝟙 X.X.toSchPseudofunctor)
    (hcoh_p : eA_p.hom ▷ p.left =
      (α_ δ_p (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left p.left) p.left).hom ≫
      δ_p ◁ (twoFibreProductComm.{u, u + 1} p.left p.left).hom ≫
      (α_ δ_p (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left p.left) p.left).inv ≫
      eB_p.hom ▷ p.left)
    {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} (StackOver.twoFibreProductSnd p g).left
        (StackOver.twoFibreProductSnd p g).left))
    (b : Scheme.{u}ᵒᵖ) :
    (pullbackDiagFiberFunctor p g δ_p eA_p eB_p hcoh_p t b).IsEquivalence := by
  let E := pullbackDiagFiberFunctor p g δ_p eA_p eB_p hcoh_p t b
  have hA_hi : ∀ x : X.X.toSchPseudofunctor.obj ⟨b⟩,
      (eA_p.hom.as.app ⟨b⟩).toNatTrans.app x ≫ (eA_p.inv.as.app ⟨b⟩).toNatTrans.app x = 𝟙 _ :=
    fun x => congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app x) eA_p.hom_inv_id
  have hA_ih : ∀ x : X.X.toSchPseudofunctor.obj ⟨b⟩,
      (eA_p.inv.as.app ⟨b⟩).toNatTrans.app x ≫ (eA_p.hom.as.app ⟨b⟩).toNatTrans.app x = 𝟙 _ :=
    fun x => congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app x) eA_p.inv_hom_id
  have hB_hi : ∀ x : X.X.toSchPseudofunctor.obj ⟨b⟩,
      (eB_p.hom.as.app ⟨b⟩).toNatTrans.app x ≫ (eB_p.inv.as.app ⟨b⟩).toNatTrans.app x = 𝟙 _ :=
    fun x => congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app x) eB_p.hom_inv_id
  have hB_ih : ∀ x : X.X.toSchPseudofunctor.obj ⟨b⟩,
      (eB_p.inv.as.app ⟨b⟩).toNatTrans.app x ≫ (eB_p.hom.as.app ⟨b⟩).toNatTrans.app x = 𝟙 _ :=
    fun x => congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app x) eB_p.inv_hom_id
  have hcoh_pt : ∀ x : X.X.toSchPseudofunctor.obj ⟨b⟩,
      (p.left.app ⟨b⟩).toFunctor.map ((eA_p.hom.as.app ⟨b⟩).toNatTrans.app x) =
        ((δ_p.app ⟨b⟩).toFunctor.obj x).iso.hom ≫
          (p.left.app ⟨b⟩).toFunctor.map ((eB_p.hom.as.app ⟨b⟩).toNatTrans.app x) := by
    intro x
    have h := congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app x) hcoh_p
    simpa [twoFibreProductComm, TauCeti.Stack.twoFiberProduct.fst, TauCeti.Stack.twoFiberProduct.snd] using h
  have : E.Faithful := ⟨fun {z₁ z₂} k l hkl => by
    have hsnd : k.snd = l.snd := congrArg (fun q => q.snd) hkl
    have hfst_eq : ∀ (m : z₁ ⟶ z₂),
        m.fst = (eA_p.inv.as.app ⟨b⟩).toNatTrans.app z₁.fst ≫
          z₁.iso.hom.fst ≫ ((t.app ⟨b⟩).toFunctor.map m.snd).fst.fst ≫
          z₂.iso.inv.fst ≫ (eA_p.hom.as.app ⟨b⟩).toNatTrans.app z₂.fst := by
      intro m
      have hm_fst : ((δ_p.app ⟨b⟩).toFunctor.map m.fst).fst ≫ z₂.iso.hom.fst =
          z₁.iso.hom.fst ≫ ((t.app ⟨b⟩).toFunctor.map m.snd).fst.fst :=
        congrArg Limits.CategoricalPullback.Hom.fst m.w
      have heA_nat : ((δ_p.app ⟨b⟩).toFunctor.map m.fst).fst ≫
          (eA_p.hom.as.app ⟨b⟩).toNatTrans.app z₂.fst =
          (eA_p.hom.as.app ⟨b⟩).toNatTrans.app z₁.fst ≫ m.fst :=
        (eA_p.hom.as.app ⟨b⟩).toNatTrans.naturality m.fst
      calc m.fst
          = (eA_p.inv.as.app ⟨b⟩).toNatTrans.app z₁.fst ≫
              ((eA_p.hom.as.app ⟨b⟩).toNatTrans.app z₁.fst ≫ m.fst) := by
            rw [← Category.assoc, hA_ih z₁.fst, Category.id_comp]
        _ = (eA_p.inv.as.app ⟨b⟩).toNatTrans.app z₁.fst ≫
              ((δ_p.app ⟨b⟩).toFunctor.map m.fst).fst ≫
              (eA_p.hom.as.app ⟨b⟩).toNatTrans.app z₂.fst := by
            rw [← heA_nat]
        _ = (eA_p.inv.as.app ⟨b⟩).toNatTrans.app z₁.fst ≫
              (((δ_p.app ⟨b⟩).toFunctor.map m.fst).fst ≫ z₂.iso.hom.fst) ≫
              z₂.iso.inv.fst ≫ (eA_p.hom.as.app ⟨b⟩).toNatTrans.app z₂.fst := by
            simp only [Category.assoc]
            rw [← Category.assoc z₂.iso.hom.fst,
              show z₂.iso.hom.fst ≫ z₂.iso.inv.fst = 𝟙 _ from
                congrArg Limits.CategoricalPullback.Hom.fst z₂.iso.hom_inv_id,
              Category.id_comp]
        _ = _ := by rw [hm_fst]; simp only [Category.assoc]
    apply Limits.CategoricalPullback.hom_ext
    · rw [hfst_eq k, hfst_eq l, hsnd]
    · exact hsnd⟩
  have : E.Full := ⟨fun {z₁ z₂} m => by
    have hm_fst : m.fst = ((t.app ⟨b⟩).toFunctor.map m.snd).fst := by
      have mw := congrArg Limits.CategoricalPullback.Hom.fst m.w
      exact (Category.comp_id _).symm.trans (mw.trans (Category.id_comp _))
    have hm_snd : m.fst.fst ≫
        (z₂.iso.inv.fst ≫ (eA_p.hom.as.app ⟨b⟩).toNatTrans.app z₂.fst ≫
          (eB_p.inv.as.app ⟨b⟩).toNatTrans.app z₂.fst ≫ z₂.iso.hom.snd) =
        (z₁.iso.inv.fst ≫ (eA_p.hom.as.app ⟨b⟩).toNatTrans.app z₁.fst ≫
          (eB_p.inv.as.app ⟨b⟩).toNatTrans.app z₁.fst ≫ z₁.iso.hom.snd) ≫
          ((t.app ⟨b⟩).toFunctor.map m.snd).snd.fst :=
      congrArg (fun q => q.snd.fst) m.w
    let kfst : z₁.fst ⟶ z₂.fst :=
      (eA_p.inv.as.app ⟨b⟩).toNatTrans.app z₁.fst ≫
        z₁.iso.hom.fst ≫ ((t.app ⟨b⟩).toFunctor.map m.snd).fst.fst ≫
        z₂.iso.inv.fst ≫ (eA_p.hom.as.app ⟨b⟩).toNatTrans.app z₂.fst
    refine ⟨⟨kfst, m.snd, ?_⟩, ?_⟩
    · apply Limits.CategoricalPullback.hom_ext
      · have heA_nat : ((δ_p.app ⟨b⟩).toFunctor.map kfst).fst ≫
            (eA_p.hom.as.app ⟨b⟩).toNatTrans.app z₂.fst =
            (eA_p.hom.as.app ⟨b⟩).toNatTrans.app z₁.fst ≫ kfst :=
          (eA_p.hom.as.app ⟨b⟩).toNatTrans.naturality kfst
        change ((δ_p.app ⟨b⟩).toFunctor.map kfst).fst ≫ z₂.iso.hom.fst =
          z₁.iso.hom.fst ≫ ((t.app ⟨b⟩).toFunctor.map m.snd).fst.fst
        calc ((δ_p.app ⟨b⟩).toFunctor.map kfst).fst ≫ z₂.iso.hom.fst
            = (((δ_p.app ⟨b⟩).toFunctor.map kfst).fst ≫
                (eA_p.hom.as.app ⟨b⟩).toNatTrans.app z₂.fst) ≫
                (eA_p.inv.as.app ⟨b⟩).toNatTrans.app z₂.fst ≫ z₂.iso.hom.fst := by
              simp only [Category.assoc]
              rw [← Category.assoc ((eA_p.hom.as.app ⟨b⟩).toNatTrans.app z₂.fst),
                hA_hi z₂.fst, Category.id_comp]
          _ = ((eA_p.hom.as.app ⟨b⟩).toNatTrans.app z₁.fst ≫ kfst) ≫
                (eA_p.inv.as.app ⟨b⟩).toNatTrans.app z₂.fst ≫ z₂.iso.hom.fst := by
              rw [heA_nat]
          _ = z₁.iso.hom.fst ≫ ((t.app ⟨b⟩).toFunctor.map m.snd).fst.fst := by
              dsimp only [kfst]
              simp only [Category.assoc]
              rw [← Category.assoc ((eA_p.hom.as.app ⟨b⟩).toNatTrans.app z₁.fst),
                hA_hi z₁.fst, Category.id_comp,
                ← Category.assoc ((eA_p.hom.as.app ⟨b⟩).toNatTrans.app z₂.fst),
                hA_hi z₂.fst, Category.id_comp,
                show z₂.iso.inv.fst ≫ z₂.iso.hom.fst = 𝟙 _ from
                  congrArg Limits.CategoricalPullback.Hom.fst z₂.iso.inv_hom_id]
              erw [Category.comp_id]
      · have heB_nat : ((δ_p.app ⟨b⟩).toFunctor.map kfst).snd ≫
            (eB_p.hom.as.app ⟨b⟩).toNatTrans.app z₂.fst =
            (eB_p.hom.as.app ⟨b⟩).toNatTrans.app z₁.fst ≫ kfst :=
          (eB_p.hom.as.app ⟨b⟩).toNatTrans.naturality kfst
        rw [hm_fst] at hm_snd
        change ((δ_p.app ⟨b⟩).toFunctor.map kfst).snd ≫ z₂.iso.hom.snd =
          z₁.iso.hom.snd ≫ ((t.app ⟨b⟩).toFunctor.map m.snd).snd.fst
        calc ((δ_p.app ⟨b⟩).toFunctor.map kfst).snd ≫ z₂.iso.hom.snd
            = (((δ_p.app ⟨b⟩).toFunctor.map kfst).snd ≫
                (eB_p.hom.as.app ⟨b⟩).toNatTrans.app z₂.fst) ≫
                (eB_p.inv.as.app ⟨b⟩).toNatTrans.app z₂.fst ≫ z₂.iso.hom.snd := by
              simp only [Category.assoc]
              rw [← Category.assoc ((eB_p.hom.as.app ⟨b⟩).toNatTrans.app z₂.fst),
                hB_hi z₂.fst, Category.id_comp]
          _ = ((eB_p.hom.as.app ⟨b⟩).toNatTrans.app z₁.fst ≫ kfst) ≫
                (eB_p.inv.as.app ⟨b⟩).toNatTrans.app z₂.fst ≫ z₂.iso.hom.snd := by
              rw [heB_nat]
          _ = (eB_p.hom.as.app ⟨b⟩).toNatTrans.app z₁.fst ≫
                (eA_p.inv.as.app ⟨b⟩).toNatTrans.app z₁.fst ≫ z₁.iso.hom.fst ≫
                (((t.app ⟨b⟩).toFunctor.map m.snd).fst.fst ≫
                  (z₂.iso.inv.fst ≫ (eA_p.hom.as.app ⟨b⟩).toNatTrans.app z₂.fst ≫
                    (eB_p.inv.as.app ⟨b⟩).toNatTrans.app z₂.fst ≫ z₂.iso.hom.snd)) := by
              dsimp only [kfst]; simp only [Category.assoc]
          _ = (eB_p.hom.as.app ⟨b⟩).toNatTrans.app z₁.fst ≫
                (eA_p.inv.as.app ⟨b⟩).toNatTrans.app z₁.fst ≫ z₁.iso.hom.fst ≫
                ((z₁.iso.inv.fst ≫ (eA_p.hom.as.app ⟨b⟩).toNatTrans.app z₁.fst ≫
                  (eB_p.inv.as.app ⟨b⟩).toNatTrans.app z₁.fst ≫ z₁.iso.hom.snd) ≫
                  ((t.app ⟨b⟩).toFunctor.map m.snd).snd.fst) := by
              rw [hm_snd]
          _ = z₁.iso.hom.snd ≫ ((t.app ⟨b⟩).toFunctor.map m.snd).snd.fst := by
              simp only [Category.assoc]
              rw [← Category.assoc z₁.iso.hom.fst,
                show z₁.iso.hom.fst ≫ z₁.iso.inv.fst = 𝟙 _ from
                  congrArg Limits.CategoricalPullback.Hom.fst z₁.iso.hom_inv_id,
                Category.id_comp, ← Category.assoc ((eA_p.inv.as.app ⟨b⟩).toNatTrans.app z₁.fst),
                hA_ih z₁.fst, Category.id_comp,
                ← Category.assoc ((eB_p.hom.as.app ⟨b⟩).toNatTrans.app z₁.fst),
                hB_hi z₁.fst, Category.id_comp]
    · apply Limits.CategoricalPullback.hom_ext
      · exact hm_fst.symm
      · rfl⟩
  have : E.EssSurj := ⟨fun y => by
    set w := (t.app ⟨b⟩).toFunctor.obj y.snd
    let z : Limits.CategoricalPullback (δ_p.app ⟨b⟩).toFunctor
        ((t.vcomp (pullbackDiagSquareMap p g)).app ⟨b⟩).toFunctor :=
      { fst := y.fst.fst
        snd := y.snd
        iso := Limits.CategoricalPullback.mkIso
          { hom := (eA_p.hom.as.app ⟨b⟩).toNatTrans.app y.fst.fst ≫ y.iso.hom.fst.fst
            inv := y.iso.inv.fst.fst ≫ (eA_p.inv.as.app ⟨b⟩).toNatTrans.app y.fst.fst
            hom_inv_id := by
              rw [Category.assoc, ← Category.assoc y.iso.hom.fst.fst,
                show y.iso.hom.fst.fst ≫ y.iso.inv.fst.fst = 𝟙 _ from
                  congrArg (fun q => q.fst.fst) y.iso.hom_inv_id,
                Category.id_comp]
              exact hA_hi y.fst.fst
            inv_hom_id := by
              rw [Category.assoc, ← Category.assoc ((eA_p.inv.as.app ⟨b⟩).toNatTrans.app y.fst.fst),
                hA_ih y.fst.fst, Category.id_comp]
              exact congrArg (fun q => q.fst.fst) y.iso.inv_hom_id }
          { hom := (eB_p.hom.as.app ⟨b⟩).toNatTrans.app y.fst.fst ≫ y.iso.hom.snd.fst
            inv := y.iso.inv.snd.fst ≫ (eB_p.inv.as.app ⟨b⟩).toNatTrans.app y.fst.fst
            hom_inv_id := by
              rw [Category.assoc, ← Category.assoc y.iso.hom.snd.fst,
                show y.iso.hom.snd.fst ≫ y.iso.inv.snd.fst = 𝟙 _ from
                  congrArg (fun q => q.snd.fst) y.iso.hom_inv_id,
                Category.id_comp]
              exact hB_hi y.fst.fst
            inv_hom_id := by
              rw [Category.assoc, ← Category.assoc ((eB_p.inv.as.app ⟨b⟩).toNatTrans.app y.fst.fst),
                hB_ih y.fst.fst, Category.id_comp]
              exact congrArg (fun q => q.snd.fst) y.iso.inv_hom_id }
          (by
            have hy1 : (p.left.app ⟨b⟩).toFunctor.map y.iso.hom.fst.fst ≫ w.fst.iso.hom =
                y.fst.iso.hom ≫ (g.left.app ⟨b⟩).toFunctor.map y.iso.hom.fst.snd :=
              y.iso.hom.fst.w
            have hy2 : (p.left.app ⟨b⟩).toFunctor.map y.iso.hom.snd.fst ≫ w.snd.iso.hom =
                y.fst.iso.hom ≫ (g.left.app ⟨b⟩).toFunctor.map y.iso.hom.snd.snd :=
              y.iso.hom.snd.w
            have hyw : y.iso.hom.fst.snd ≫ w.iso.hom = y.iso.hom.snd.snd :=
              y.iso.hom.w.trans (Category.id_comp _)
            change (p.left.app ⟨b⟩).toFunctor.map
                ((eA_p.hom.as.app ⟨b⟩).toNatTrans.app y.fst.fst ≫ y.iso.hom.fst.fst) ≫
                (w.fst.iso.hom ≫ (g.left.app ⟨b⟩).toFunctor.map w.iso.hom ≫ w.snd.iso.inv) =
              ((δ_p.app ⟨b⟩).toFunctor.obj y.fst.fst).iso.hom ≫
                (p.left.app ⟨b⟩).toFunctor.map
                  ((eB_p.hom.as.app ⟨b⟩).toNatTrans.app y.fst.fst ≫ y.iso.hom.snd.fst)
            simp only [CategoryTheory.Functor.map_comp, Category.assoc]
            rw [← Category.assoc ((p.left.app ⟨b⟩).toFunctor.map y.iso.hom.fst.fst), hy1]
            simp only [Category.assoc]
            rw [← Category.assoc ((g.left.app ⟨b⟩).toFunctor.map y.iso.hom.fst.snd),
              ← CategoryTheory.Functor.map_comp, hyw,
              ← Category.assoc y.fst.iso.hom, ← hy2, Category.assoc, Iso.hom_inv_id,
              Category.comp_id, hcoh_pt y.fst.fst, Category.assoc]) }
    refine ⟨z, ⟨Limits.CategoricalPullback.mkIso
      { hom := y.iso.inv.fst
        inv := y.iso.hom.fst
        hom_inv_id := congrArg Limits.CategoricalPullback.Hom.fst y.iso.inv_hom_id
        inv_hom_id := congrArg Limits.CategoricalPullback.Hom.fst y.iso.hom_inv_id }
      (Iso.refl y.snd) ?_⟩⟩
    apply Limits.CategoricalPullback.hom_ext
    · change y.iso.inv.fst ≫ y.iso.hom.fst = 𝟙 _ ≫ ((t.app ⟨b⟩).toFunctor.map (𝟙 y.snd)).fst
      rw [CategoryTheory.Functor.map_id, Category.id_comp]
      exact congrArg Limits.CategoricalPullback.Hom.fst y.iso.inv_hom_id
    · apply Limits.CategoricalPullback.hom_ext
      · change y.iso.inv.fst.fst ≫ y.iso.hom.snd.fst =
          ((y.iso.inv.fst.fst ≫ (eA_p.inv.as.app ⟨b⟩).toNatTrans.app y.fst.fst) ≫
            (eA_p.hom.as.app ⟨b⟩).toNatTrans.app y.fst.fst ≫
            (eB_p.inv.as.app ⟨b⟩).toNatTrans.app y.fst.fst ≫
            ((eB_p.hom.as.app ⟨b⟩).toNatTrans.app y.fst.fst ≫ y.iso.hom.snd.fst)) ≫
            ((t.app ⟨b⟩).toFunctor.map (𝟙 y.snd)).snd.fst
        rw [CategoryTheory.Functor.map_id]
        simp only [Category.assoc]
        erw [Category.comp_id]
        rw [← Category.assoc ((eA_p.inv.as.app ⟨b⟩).toNatTrans.app y.fst.fst),
          hA_ih y.fst.fst, Category.id_comp,
          ← Category.assoc ((eB_p.inv.as.app ⟨b⟩).toNatTrans.app y.fst.fst),
          hB_ih y.fst.fst, Category.id_comp]
      · change y.iso.inv.fst.snd ≫ y.iso.hom.snd.snd =
          w.iso.hom ≫ ((t.app ⟨b⟩).toFunctor.map (𝟙 y.snd)).snd.snd
        rw [CategoryTheory.Functor.map_id]
        have hyw : y.iso.hom.fst.snd ≫ w.iso.hom = y.iso.hom.snd.snd :=
          y.iso.hom.w.trans (Category.id_comp _)
        rw [← hyw, ← Category.assoc,
          show y.iso.inv.fst.snd ≫ y.iso.hom.fst.snd = 𝟙 _ from
            congrArg (fun q => q.fst.snd) y.iso.inv_hom_id,
          Category.id_comp]
        exact (Category.comp_id _).symm⟩
  exact {}

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the fibrewise comparison functor `pullbackDiagFiberFunctor` with respect to
restriction along a scheme morphism. -/
private noncomputable def pullbackDiagFiberNat {B : Scheme.{u}} {X Y Y' : StackOver B}
    (p : StackOver.Hom X Y) (g : StackOver.Hom Y' Y)
    (δ_p : X.X.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} p.left p.left)
    (eA_p : δ_p ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left p.left ≅ 𝟙 X.X.toSchPseudofunctor)
    (eB_p : δ_p ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left p.left ≅ 𝟙 X.X.toSchPseudofunctor)
    (hcoh_p : eA_p.hom ▷ p.left =
      (α_ δ_p (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left p.left) p.left).hom ≫
      δ_p ◁ (twoFibreProductComm.{u, u + 1} p.left p.left).hom ≫
      (α_ δ_p (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left p.left) p.left).inv ≫
      eB_p.hom ▷ p.left)
    {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} (StackOver.twoFibreProductSnd p g).left
        (StackOver.twoFibreProductSnd p g).left))
    {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') :
    TauCeti.Stack.twoFiberProduct.map.{u + 1, u} δ_p (t.vcomp (pullbackDiagSquareMap p g)) u ⋙
        pullbackDiagFiberFunctor p g δ_p eA_p eB_p hcoh_p t b' ≅
      pullbackDiagFiberFunctor p g δ_p eA_p eB_p hcoh_p t b ⋙
    TauCeti.Stack.twoFiberProduct.map.{u + 1, u}
      (pullbackDiag.{u + 1, u, u + 1, u} (C := Scheme.{u})
        (StackOver.twoFibreProductSnd p g).left) t u :=
  let Φ := pullbackDiagSquareMap p g
  let t' := t.vcomp Φ
  let δ' := pullbackDiag.{u + 1, u, u + 1, u} (C := Scheme.{u})
    (StackOver.twoFibreProductSnd p g).left
  let E (c : Scheme.{u}ᵒᵖ) := pullbackDiagFiberFunctor p g δ_p eA_p eB_p hcoh_p t c
  NatIso.ofComponents
    (fun z => Limits.CategoricalPullback.mkIso
      { hom := ((t.naturality u.toLoc).hom.toNatTrans.app z.snd).fst
        inv := ((t.naturality u.toLoc).inv.toNatTrans.app z.snd).fst
        hom_inv_id := congrArg Limits.CategoricalPullback.Hom.fst
          (Cat.Hom.hom_inv_id_toNatTrans_app (t.naturality u.toLoc) z.snd)
        inv_hom_id := congrArg Limits.CategoricalPullback.Hom.fst
          (Cat.Hom.inv_hom_id_toNatTrans_app (t.naturality u.toLoc) z.snd) }
      (Iso.refl _)
      (by
        apply Limits.CategoricalPullback.hom_ext
        · change ((t.naturality u.toLoc).hom.toNatTrans.app z.snd).fst ≫
              ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} δ' t u).obj ((E b).obj z)).iso.hom.fst =
            𝟙 _ ≫ ((t.app ⟨b'⟩).toFunctor.map (𝟙 _)).fst
          have hiso : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} δ' t u).obj ((E b).obj z)).iso.hom.fst =
              𝟙 _ ≫ ((StackOver.twoFibreProduct p g).X.toSchPseudofunctor.map u.toLoc).toFunctor.map
                (𝟙 _) ≫ ((t.naturality u.toLoc).inv.toNatTrans.app z.snd).fst :=
            congrArg Limits.CategoricalPullback.Hom.fst
              (twoFibreProduct_map_obj_iso_hom.{u, u + 1} δ' t u ((E b).obj z))
          rw [hiso, Category.id_comp, CategoryTheory.Functor.map_id, Category.id_comp,
            Category.id_comp, show ((t.app ⟨b'⟩).toFunctor.map (𝟙 _)).fst = 𝟙 _ from
              congrArg Limits.CategoricalPullback.Hom.fst ((t.app ⟨b'⟩).toFunctor.map_id _)]
          exact congrArg Limits.CategoricalPullback.Hom.fst
            (Cat.Hom.hom_inv_id_toNatTrans_app (t.naturality u.toLoc) z.snd)
        · apply Limits.CategoricalPullback.hom_ext
          · have hA_nat : ((δ_p.naturality u.toLoc).hom.toNatTrans.app z.fst).fst ≫
                (X.X.toSchPseudofunctor.map u.toLoc).toFunctor.map
                  ((eA_p.hom.as.app ⟨b⟩).toNatTrans.app z.fst) =
                (eA_p.hom.as.app ⟨b'⟩).toNatTrans.app
                  ((X.X.toSchPseudofunctor.map u.toLoc).toFunctor.obj z.fst) := by
              have h := (congrArg (fun m => m.toNatTrans.app z.fst)
                (eA_p.hom.as.naturality u.toLoc)).symm
              simp [TauCeti.Stack.twoFiberProduct.fst] at h
              erw [Category.comp_id] at h
              exact h
            have hB_nat : ((δ_p.naturality u.toLoc).hom.toNatTrans.app z.fst).snd ≫
                (X.X.toSchPseudofunctor.map u.toLoc).toFunctor.map
                  ((eB_p.hom.as.app ⟨b⟩).toNatTrans.app z.fst) =
                (eB_p.hom.as.app ⟨b'⟩).toNatTrans.app
                  ((X.X.toSchPseudofunctor.map u.toLoc).toFunctor.obj z.fst) := by
              have h := (congrArg (fun m => m.toNatTrans.app z.fst)
                (eB_p.hom.as.naturality u.toLoc)).symm
              simp [TauCeti.Stack.twoFiberProduct.snd] at h
              erw [Category.comp_id] at h
              exact h
            have hA_hom_b : (eA_p.hom.as.app ⟨b⟩).toNatTrans.app z.fst ≫
                (eA_p.inv.as.app ⟨b⟩).toNatTrans.app z.fst = 𝟙 _ :=
              congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app z.fst) eA_p.hom_inv_id
            have hA_inv_b' : (eA_p.inv.as.app ⟨b'⟩).toNatTrans.app
                  ((X.X.toSchPseudofunctor.map u.toLoc).toFunctor.obj z.fst) ≫
                (eA_p.hom.as.app ⟨b'⟩).toNatTrans.app
                  ((X.X.toSchPseudofunctor.map u.toLoc).toFunctor.obj z.fst) = 𝟙 _ :=
              congrArg (fun m => (m.as.app ⟨b'⟩).toNatTrans.app
                ((X.X.toSchPseudofunctor.map u.toLoc).toFunctor.obj z.fst)) eA_p.inv_hom_id
            have hA_hom_b' : (eA_p.hom.as.app ⟨b'⟩).toNatTrans.app
                  ((X.X.toSchPseudofunctor.map u.toLoc).toFunctor.obj z.fst) ≫
                (eA_p.inv.as.app ⟨b'⟩).toNatTrans.app
                  ((X.X.toSchPseudofunctor.map u.toLoc).toFunctor.obj z.fst) = 𝟙 _ :=
              congrArg (fun m => (m.as.app ⟨b'⟩).toNatTrans.app
                ((X.X.toSchPseudofunctor.map u.toLoc).toFunctor.obj z.fst)) eA_p.hom_inv_id
            have hB_hom_b : (eB_p.hom.as.app ⟨b⟩).toNatTrans.app z.fst ≫
                (eB_p.inv.as.app ⟨b⟩).toNatTrans.app z.fst = 𝟙 _ :=
              congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app z.fst) eB_p.hom_inv_id
            have hB_inv_b' : (eB_p.inv.as.app ⟨b'⟩).toNatTrans.app
                  ((X.X.toSchPseudofunctor.map u.toLoc).toFunctor.obj z.fst) ≫
                (eB_p.hom.as.app ⟨b'⟩).toNatTrans.app
                  ((X.X.toSchPseudofunctor.map u.toLoc).toFunctor.obj z.fst) = 𝟙 _ :=
              congrArg (fun m => (m.as.app ⟨b'⟩).toNatTrans.app
                ((X.X.toSchPseudofunctor.map u.toLoc).toFunctor.obj z.fst)) eB_p.inv_hom_id
            have ht'_hom := Pseudofunctor.StrongTrans.comp_naturality_hom_app t Φ u.toLoc z.snd
            have ht'_fst : ((t'.naturality u.toLoc).hom.toNatTrans.app z.snd).fst =
                ((t.naturality u.toLoc).hom.toNatTrans.app z.snd).fst.fst :=
              (congrArg Limits.CategoricalPullback.Hom.fst ht'_hom).trans (Category.comp_id _)
            have ht'_snd : ((t'.naturality u.toLoc).hom.toNatTrans.app z.snd).snd =
                ((t.naturality u.toLoc).hom.toNatTrans.app z.snd).snd.fst :=
              (congrArg Limits.CategoricalPullback.Hom.snd ht'_hom).trans (Category.comp_id _)
            let α₁_b : z.fst ≅ ((t.app ⟨b⟩).toFunctor.obj z.snd).fst.fst :=
              ⟨(eA_p.inv.as.app ⟨b⟩).toNatTrans.app z.fst ≫ z.iso.hom.fst,
                z.iso.inv.fst ≫ (eA_p.hom.as.app ⟨b⟩).toNatTrans.app z.fst,
                by rw [Category.assoc, ← Category.assoc z.iso.hom.fst,
                     show z.iso.hom.fst ≫ z.iso.inv.fst = 𝟙 _ from
                       congrArg Limits.CategoricalPullback.Hom.fst z.iso.hom_inv_id]
                   erw [Category.id_comp]
                   exact congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app z.fst) eA_p.inv_hom_id,
                by rw [Category.assoc, ← Category.assoc ((eA_p.hom.as.app ⟨b⟩).toNatTrans.app z.fst),
                     hA_hom_b]
                   erw [Category.id_comp]
                   exact congrArg Limits.CategoricalPullback.Hom.fst z.iso.inv_hom_id⟩
            let α₁_b' : (X.X.toSchPseudofunctor.map u.toLoc).toFunctor.obj z.fst ≅
                ((t.app ⟨b'⟩).toFunctor.obj
                  (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj z.snd)).fst.fst :=
              ⟨(eA_p.inv.as.app ⟨b'⟩).toNatTrans.app _ ≫
                  ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} δ_p t' u).obj z).iso.hom.fst,
                ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} δ_p t' u).obj z).iso.inv.fst ≫
                  (eA_p.hom.as.app ⟨b'⟩).toNatTrans.app _,
                by rw [Category.assoc,
                     ← Category.assoc ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} δ_p t' u).obj z).iso.hom.fst,
                     show ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} δ_p t' u).obj z).iso.hom.fst ≫
                         ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} δ_p t' u).obj z).iso.inv.fst = 𝟙 _ from
                       congrArg Limits.CategoricalPullback.Hom.fst
                         ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} δ_p t' u).obj z).iso.hom_inv_id]
                   erw [Category.id_comp]
                   exact hA_inv_b',
                by erw [Category.assoc, ← Category.assoc ((eA_p.hom.as.app ⟨b'⟩).toNatTrans.app _),
                     hA_hom_b', Category.id_comp]
                   exact congrArg Limits.CategoricalPullback.Hom.fst
                     ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} δ_p t' u).obj z).iso.inv_hom_id⟩
            have hα₁' : α₁_b'.hom ≫ ((t'.naturality u.toLoc).hom.toNatTrans.app z.snd).fst =
                (X.X.toSchPseudofunctor.map u.toLoc).toFunctor.map α₁_b.hom := by
              dsimp only [α₁_b, α₁_b']
              have hiso : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} δ_p t' u).obj z).iso.hom.fst =
                  ((δ_p.naturality u.toLoc).hom.toNatTrans.app z.fst).fst ≫
                    (X.X.toSchPseudofunctor.map u.toLoc).toFunctor.map z.iso.hom.fst ≫
                    ((t'.naturality u.toLoc).inv.toNatTrans.app z.snd).fst :=
                congrArg Limits.CategoricalPullback.Hom.fst
                  (twoFibreProduct_map_obj_iso_hom.{u, u + 1} δ_p t' u z)
              rw [hiso, Category.assoc, Category.assoc, Category.assoc,
                show ((t'.naturality u.toLoc).inv.toNatTrans.app z.snd).fst ≫
                    ((t'.naturality u.toLoc).hom.toNatTrans.app z.snd).fst = 𝟙 _ from
                  congrArg Limits.CategoricalPullback.Hom.fst
                    (Cat.Hom.inv_hom_id_toNatTrans_app (t'.naturality u.toLoc) z.snd)]
              erw [Category.comp_id]
              rw [← Category.assoc, CategoryTheory.Functor.map_comp]
              congr 1
              calc (eA_p.inv.as.app ⟨b'⟩).toNatTrans.app _ ≫
                    ((δ_p.naturality u.toLoc).hom.toNatTrans.app z.fst).fst
                  = (eA_p.inv.as.app ⟨b'⟩).toNatTrans.app _ ≫
                      ((δ_p.naturality u.toLoc).hom.toNatTrans.app z.fst).fst ≫
                      ((X.X.toSchPseudofunctor.map u.toLoc).toFunctor.map
                          ((eA_p.hom.as.app ⟨b⟩).toNatTrans.app z.fst) ≫
                        (X.X.toSchPseudofunctor.map u.toLoc).toFunctor.map
                          ((eA_p.inv.as.app ⟨b⟩).toNatTrans.app z.fst)) := by
                    rw [← CategoryTheory.Functor.map_comp, hA_hom_b]
                    erw [CategoryTheory.Functor.map_id, Category.comp_id]
                _ = (eA_p.inv.as.app ⟨b'⟩).toNatTrans.app _ ≫
                      ((eA_p.hom.as.app ⟨b'⟩).toNatTrans.app _) ≫
                      (X.X.toSchPseudofunctor.map u.toLoc).toFunctor.map
                        ((eA_p.inv.as.app ⟨b⟩).toNatTrans.app z.fst) := by
                    rw [← Category.assoc (((δ_p.naturality u.toLoc).hom.toNatTrans.app z.fst).fst),
                      hA_nat]; rfl
                _ = _ := by erw [← Category.assoc, hA_inv_b', Category.id_comp]
            have hα₂' : ((eB_p.inv.as.app ⟨b'⟩).toNatTrans.app _ ≫
                  ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} δ_p t' u).obj z).iso.hom.snd) ≫
                  ((t'.naturality u.toLoc).hom.toNatTrans.app z.snd).snd =
                (X.X.toSchPseudofunctor.map u.toLoc).toFunctor.map
                  ((eB_p.inv.as.app ⟨b⟩).toNatTrans.app z.fst ≫ z.iso.hom.snd) := by
              have hiso : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} δ_p t' u).obj z).iso.hom.snd =
                  ((δ_p.naturality u.toLoc).hom.toNatTrans.app z.fst).snd ≫
                    (X.X.toSchPseudofunctor.map u.toLoc).toFunctor.map z.iso.hom.snd ≫
                    ((t'.naturality u.toLoc).inv.toNatTrans.app z.snd).snd :=
                congrArg Limits.CategoricalPullback.Hom.snd
                  (twoFibreProduct_map_obj_iso_hom.{u, u + 1} δ_p t' u z)
              rw [hiso, Category.assoc, Category.assoc, Category.assoc,
                show ((t'.naturality u.toLoc).inv.toNatTrans.app z.snd).snd ≫
                    ((t'.naturality u.toLoc).hom.toNatTrans.app z.snd).snd = 𝟙 _ from
                  congrArg Limits.CategoricalPullback.Hom.snd
                    (Cat.Hom.inv_hom_id_toNatTrans_app (t'.naturality u.toLoc) z.snd)]
              erw [Category.comp_id]
              rw [← Category.assoc, CategoryTheory.Functor.map_comp]
              congr 1
              calc (eB_p.inv.as.app ⟨b'⟩).toNatTrans.app _ ≫
                    ((δ_p.naturality u.toLoc).hom.toNatTrans.app z.fst).snd
                  = (eB_p.inv.as.app ⟨b'⟩).toNatTrans.app _ ≫
                      ((δ_p.naturality u.toLoc).hom.toNatTrans.app z.fst).snd ≫
                      ((X.X.toSchPseudofunctor.map u.toLoc).toFunctor.map
                          ((eB_p.hom.as.app ⟨b⟩).toNatTrans.app z.fst) ≫
                        (X.X.toSchPseudofunctor.map u.toLoc).toFunctor.map
                          ((eB_p.inv.as.app ⟨b⟩).toNatTrans.app z.fst)) := by
                    rw [← CategoryTheory.Functor.map_comp, hB_hom_b]
                    erw [CategoryTheory.Functor.map_id, Category.comp_id]
                _ = (eB_p.inv.as.app ⟨b'⟩).toNatTrans.app _ ≫
                      ((eB_p.hom.as.app ⟨b'⟩).toNatTrans.app _) ≫
                      (X.X.toSchPseudofunctor.map u.toLoc).toFunctor.map
                        ((eB_p.inv.as.app ⟨b⟩).toNatTrans.app z.fst) := by
                    rw [← Category.assoc (((δ_p.naturality u.toLoc).hom.toNatTrans.app z.fst).snd),
                      hB_nat]; rfl
                _ = _ := by erw [← Category.assoc, hB_inv_b', Category.id_comp]
            have hiso_δ' : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} δ' t u).obj ((E b).obj z)).iso.hom.snd.fst =
                𝟙 _ ≫ (X.X.toSchPseudofunctor.map u.toLoc).toFunctor.map
                  (α₁_b.inv ≫ ((eB_p.inv.as.app ⟨b⟩).toNatTrans.app z.fst ≫ z.iso.hom.snd)) ≫
                  ((t.naturality u.toLoc).inv.toNatTrans.app z.snd).snd.fst := by
              have h : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} δ' t u).obj ((E b).obj z)).iso.hom.snd.fst =
                  𝟙 _ ≫ (X.X.toSchPseudofunctor.map u.toLoc).toFunctor.map
                    (z.iso.inv.fst ≫ (eA_p.hom.as.app ⟨b⟩).toNatTrans.app z.fst ≫
                      (eB_p.inv.as.app ⟨b⟩).toNatTrans.app z.fst ≫ z.iso.hom.snd) ≫
                    ((t.naturality u.toLoc).inv.toNatTrans.app z.snd).snd.fst :=
                congrArg (fun q => q.snd.fst)
                  (twoFibreProduct_map_obj_iso_hom.{u, u + 1} δ' t u ((E b).obj z))
              rw [h]
              congr 2; congr 1
              dsimp only [α₁_b]; simp only [Category.assoc]
            have hstep : ((t'.naturality u.toLoc).hom.toNatTrans.app z.snd).fst ≫
                (X.X.toSchPseudofunctor.map u.toLoc).toFunctor.map
                  (α₁_b.inv ≫ ((eB_p.inv.as.app ⟨b⟩).toNatTrans.app z.fst ≫ z.iso.hom.snd)) =
                α₁_b'.inv ≫
                  ((eB_p.inv.as.app ⟨b'⟩).toNatTrans.app _ ≫
                    ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} δ_p t' u).obj z).iso.hom.snd) ≫
                  ((t'.naturality u.toLoc).hom.toNatTrans.app z.snd).snd := by
              calc ((t'.naturality u.toLoc).hom.toNatTrans.app z.snd).fst ≫
                    (X.X.toSchPseudofunctor.map u.toLoc).toFunctor.map
                      (α₁_b.inv ≫ ((eB_p.inv.as.app ⟨b⟩).toNatTrans.app z.fst ≫ z.iso.hom.snd))
                  = α₁_b'.inv ≫ (α₁_b'.hom ≫ ((t'.naturality u.toLoc).hom.toNatTrans.app z.snd).fst) ≫
                      (X.X.toSchPseudofunctor.map u.toLoc).toFunctor.map α₁_b.inv ≫
                      (X.X.toSchPseudofunctor.map u.toLoc).toFunctor.map
                        ((eB_p.inv.as.app ⟨b⟩).toNatTrans.app z.fst ≫ z.iso.hom.snd) := by
                    erw [CategoryTheory.Functor.map_comp, ← Category.assoc α₁_b'.inv,
                      ← Category.assoc α₁_b'.inv, Iso.inv_hom_id, Category.id_comp, Category.assoc]
                _ = α₁_b'.inv ≫
                      ((X.X.toSchPseudofunctor.map u.toLoc).toFunctor.map α₁_b.hom ≫
                        (X.X.toSchPseudofunctor.map u.toLoc).toFunctor.map α₁_b.inv) ≫
                      (X.X.toSchPseudofunctor.map u.toLoc).toFunctor.map
                        ((eB_p.inv.as.app ⟨b⟩).toNatTrans.app z.fst ≫ z.iso.hom.snd) := by
                    rw [hα₁']; simp only [Category.assoc]
                _ = α₁_b'.inv ≫
                      (X.X.toSchPseudofunctor.map u.toLoc).toFunctor.map
                        ((eB_p.inv.as.app ⟨b⟩).toNatTrans.app z.fst ≫ z.iso.hom.snd) := by
                    erw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
                      CategoryTheory.Functor.map_id, Category.id_comp]
                _ = _ := by erw [← hα₂']; rfl
            have ht_map_id_fst :
                ((t.app ⟨b'⟩).toFunctor.map
                  (𝟙 (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj z.snd))).snd.fst =
                𝟙 _ :=
              congrArg (fun q => q.snd.fst)
                ((t.app ⟨b'⟩).toFunctor.map_id
                  (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj z.snd))
            change ((t.naturality u.toLoc).hom.toNatTrans.app z.snd).fst.fst ≫
                ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} δ' t u).obj ((E b).obj z)).iso.hom.snd.fst =
              (((E b').obj ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} δ_p t' u).obj z)).iso.hom.snd.fst) ≫
                ((t.app ⟨b'⟩).toFunctor.map
                  (𝟙 (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj z.snd))).snd.fst
            rw [hiso_δ', Category.id_comp, ← Category.assoc, ← ht'_fst, hstep, ht'_snd,
              ht_map_id_fst]
            erw [Category.comp_id]
            simp only [Category.assoc]
            rw [show ((t.naturality u.toLoc).hom.toNatTrans.app z.snd).snd.fst ≫
                ((t.naturality u.toLoc).inv.toNatTrans.app z.snd).snd.fst = 𝟙 _ from
              congrArg (fun q => q.snd.fst)
                (Cat.Hom.hom_inv_id_toNatTrans_app (t.naturality u.toLoc) z.snd)]
            erw [Category.comp_id]
            dsimp only [α₁_b']
            change _ = ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} δ_p t' u).obj z).iso.inv.fst ≫
              (eA_p.hom.as.app ⟨b'⟩).toNatTrans.app _ ≫
              (eB_p.inv.as.app ⟨b'⟩).toNatTrans.app _ ≫
              ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} δ_p t' u).obj z).iso.hom.snd
            simp only [Category.assoc]
            rfl
          · have ht_map_id_snd :
                ((t.app ⟨b'⟩).toFunctor.map
                  (𝟙 (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj z.snd))).snd.snd =
                𝟙 _ :=
              congrArg (fun q => q.snd.snd)
                ((t.app ⟨b'⟩).toFunctor.map_id
                  (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj z.snd))
            change ((t.naturality u.toLoc).hom.toNatTrans.app z.snd).fst.snd ≫
                ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} δ' t u).obj ((E b).obj z)).iso.hom.snd.snd =
              ((t.app ⟨b'⟩).toFunctor.obj
                (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj z.snd)).iso.hom ≫
                ((t.app ⟨b'⟩).toFunctor.map
                  (𝟙 (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj z.snd))).snd.snd
            have hiso_snd : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} δ' t u).obj ((E b).obj z)).iso.hom.snd.snd =
                𝟙 _ ≫ (Y'.X.toSchPseudofunctor.map u.toLoc).toFunctor.map
                  ((t.app ⟨b⟩).toFunctor.obj z.snd).iso.hom ≫
                  ((t.naturality u.toLoc).inv.toNatTrans.app z.snd).snd.snd :=
              congrArg (fun q => q.snd.snd)
                (twoFibreProduct_map_obj_iso_hom.{u, u + 1} δ' t u ((E b).obj z))
            have htw : ((t.naturality u.toLoc).hom.toNatTrans.app z.snd).fst.snd ≫
                (Y'.X.toSchPseudofunctor.map u.toLoc).toFunctor.map
                  ((t.app ⟨b⟩).toFunctor.obj z.snd).iso.hom =
                ((t.app ⟨b'⟩).toFunctor.obj
                  (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj z.snd)).iso.hom ≫
                  ((t.naturality u.toLoc).hom.toNatTrans.app z.snd).snd.snd := by
              have hw : ((t.naturality u.toLoc).hom.toNatTrans.app z.snd).fst.snd ≫
                  (((TauCeti.Stack.twoFiberProduct.{u + 1, u} (StackOver.twoFibreProductSnd p g).left
                    (StackOver.twoFibreProductSnd p g).left).map u.toLoc).toFunctor.obj
                    ((t.app ⟨b⟩).toFunctor.obj z.snd)).iso.hom =
                  ((t.app ⟨b'⟩).toFunctor.obj
                    (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj z.snd)).iso.hom ≫
                    ((t.naturality u.toLoc).hom.toNatTrans.app z.snd).snd.snd :=
                ((t.naturality u.toLoc).hom.toNatTrans.app z.snd).w
              have hu := twoFibreProduct_map_obj_iso_hom.{u, u + 1}
                (StackOver.twoFibreProductSnd p g).left (StackOver.twoFibreProductSnd p g).left
                u ((t.app ⟨b⟩).toFunctor.obj z.snd)
              have hu' : (((TauCeti.Stack.twoFiberProduct.{u + 1, u} (StackOver.twoFibreProductSnd p g).left
                  (StackOver.twoFibreProductSnd p g).left).map u.toLoc).toFunctor.obj
                  ((t.app ⟨b⟩).toFunctor.obj z.snd)).iso.hom =
                  (Y'.X.toSchPseudofunctor.map u.toLoc).toFunctor.map
                    ((t.app ⟨b⟩).toFunctor.obj z.snd).iso.hom := by
                erw [hu, Category.id_comp, Category.comp_id]; rfl
              rwa [hu'] at hw
            rw [hiso_snd, Category.id_comp, ← Category.assoc, htw, Category.assoc,
              show ((t.naturality u.toLoc).hom.toNatTrans.app z.snd).snd.snd ≫
                  ((t.naturality u.toLoc).inv.toNatTrans.app z.snd).snd.snd = 𝟙 _ from
                congrArg (fun q => q.snd.snd)
                  (Cat.Hom.hom_inv_id_toNatTrans_app (t.naturality u.toLoc) z.snd),
              ht_map_id_snd]
            rfl))
    (fun {z₁ z₂} k => by
      apply Limits.CategoricalPullback.hom_ext
      · exact congrArg (fun m => m.fst)
          ((Cat.Hom.toNatIso (t.naturality u.toLoc)).hom.naturality k.snd)
      · exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- Let `X`, `Y`, `Y'` be Deligne–Mumford stacks, separated and of finite type over `B`, let
`p : X ⟶ Y` be proper and `g : Y' ⟶ Y` a morphism over `B`. Then the second projection
`X ×_Y Y' ⟶ Y'` admits a relative diagonal which is proper as a morphism of stacks. -/
@[blueprint "def.stack_layer.users.vector_bundle_homotopy.pullback_proper_diagonal"]
theorem pullback_proper_diagonal {B : Scheme.{u}} {X Y Y' : StackOver B} (p : StackOver.Hom X Y)
    (g : StackOver.Hom Y' Y)
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hY' : IsDeligneMumford Y'.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y' ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y')
    (hp : IsProperMorphismDMStacks hX hY p) :
    ∃ (δ : (StackOver.twoFibreProduct p g).X.toSchPseudofunctor ⟶
        TauCeti.Stack.twoFiberProduct.{u + 1, u} (StackOver.twoFibreProductSnd p g).left
          (StackOver.twoFibreProductSnd p g).left)
      (eA : δ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (StackOver.twoFibreProductSnd p g).left
          (StackOver.twoFibreProductSnd p g).left ≅
        𝟙 (StackOver.twoFibreProduct p g).X.toSchPseudofunctor)
      (eB : δ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (StackOver.twoFibreProductSnd p g).left
          (StackOver.twoFibreProductSnd p g).left ≅
        𝟙 (StackOver.twoFibreProduct p g).X.toSchPseudofunctor),
      eA.hom ▷ (StackOver.twoFibreProductSnd p g).left =
        (α_ δ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (StackOver.twoFibreProductSnd p g).left
          (StackOver.twoFibreProductSnd p g).left) (StackOver.twoFibreProductSnd p g).left).hom ≫
        δ ◁ (twoFibreProductComm.{u, u + 1} (StackOver.twoFibreProductSnd p g).left
          (StackOver.twoFibreProductSnd p g).left).hom ≫
        (α_ δ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (StackOver.twoFibreProductSnd p g).left
          (StackOver.twoFibreProductSnd p g).left) (StackOver.twoFibreProductSnd p g).left).inv ≫
        eB.hom ▷ (StackOver.twoFibreProductSnd p g).left ∧
      IsProperStack δ := by
  set_option backward.isDefEq.respectTransparency false in
  let _ := hY'
  obtain ⟨δ_p, eA_p, eB_p, hcoh_p, hprop_p⟩ := hp.2.2.1
  let X' : StackInGroupoids.{u} := (StackOver.twoFibreProduct p g).X
  let p' : X'.toSchPseudofunctor ⟶ Y'.X.toSchPseudofunctor :=
    (StackOver.twoFibreProductSnd p g).left
  let δ' := pullbackDiag.{u + 1, u, u + 1, u} (C := Scheme.{u})
    (StackOver.twoFibreProductSnd p g).left
  let eA' : δ' ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p' p' ≅ 𝟙 X'.toSchPseudofunctor :=
    Pseudofunctor.StrongTrans.isoMk
      (fun _ => Cat.Hom.isoMk (NatIso.ofComponents (fun _ => Iso.refl _)
        (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)))
      (by
        intro a b u; ext x
        simp [δ', pullbackDiag, TauCeti.Stack.twoFiberProduct.fst]
        erw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp])
  let eB' : δ' ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p' p' ≅ 𝟙 X'.toSchPseudofunctor :=
    Pseudofunctor.StrongTrans.isoMk
      (fun _ => Cat.Hom.isoMk (NatIso.ofComponents (fun _ => Iso.refl _)
        (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)))
      (by
        intro a b u; ext x
        simp [δ', pullbackDiag, TauCeti.Stack.twoFiberProduct.snd]
        erw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp])
  refine ⟨δ', eA', eB', ?_, ?_⟩
  · ext b x
    change (p'.app b).toFunctor.map (𝟙 _) =
      𝟙 _ ≫ (Iso.refl ((p'.app b).toFunctor.obj x)).hom ≫ 𝟙 _ ≫ (p'.app b).toFunctor.map (𝟙 _)
    simp
  · refine ⟨X'.isGroupoid, (twoFibreProductStack p' p').isGroupoid, ?_⟩
    intro T t
    let t' := t.vcomp (pullbackDiagSquareMap p g)
    obtain ⟨R, hR⟩ := hprop_p.2.2 T t'
    let E (b : Scheme.{u}ᵒᵖ) := pullbackDiagFiberFunctor p g δ_p eA_p eB_p hcoh_p t b
    let R' : SpaceRep δ' t :=
      { space := R.space
        isAlgebraicSpace := R.isAlgebraicSpace
        equiv := fun b => R.equiv b ⋙ E b
        isEquivalence := fun b =>
          let : (R.equiv b).IsEquivalence := R.isEquivalence b
          let : (E b).IsEquivalence :=
            pullbackDiagFiberFunctor_isEquivalence p g δ_p eA_p eB_p hcoh_p t b
          inferInstance
        naturality := fun {b b'} u =>
          (Functor.associator _ _ _).symm ≪≫
            Functor.isoWhiskerRight (R.naturality u) (E b') ≪≫
            Functor.associator _ _ _ ≪≫
            Functor.isoWhiskerLeft (R.equiv b)
              (pullbackDiagFiberNat p g δ_p eA_p eB_p hcoh_p t u) ≪≫
            (Functor.associator _ _ _).symm }
    have hbase : R'.toBase = R.toBase := by
      ext b x; rfl
    refine ⟨R', ?_⟩
    rw [hbase]
    exact hR

end HodgeAtoms.Stack
