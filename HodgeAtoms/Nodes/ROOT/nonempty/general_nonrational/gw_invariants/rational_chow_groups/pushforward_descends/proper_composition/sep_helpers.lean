module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.twoFibreProductDiagMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.twoFibreProductSquareMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.is_proper_stack_comp
public import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms.Stack

universe u v w

section Helpers

open Opposite Limits TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false in
/-- Fibrewise equivalence between `Y ×_{Y×_Z Y} h_T` and `(X×_Y X) ×_{X×_Z X} h_T` over `b`,
preserving the `h_T`-projection on the nose. -/
noncomputable def diagPullbackEquiv {X Y Z : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom X Y) (q : StackInGroupoids.Hom Y Z)
    (δ_q : Y.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} q q)
    (eA_q : δ_q ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q q ≅ 𝟙 Y.toSchPseudofunctor)
    (eB_q : δ_q ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q q ≅ 𝟙 Y.toSchPseudofunctor)
    (hcoh_q : eA_q.hom ▷ q = (α_ δ_q (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q q) q).hom ≫
      δ_q ◁ (twoFibreProductComm.{u, u + 1} q q).hom ≫
        (α_ δ_q (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q q) q).inv ≫ eB_q.hom ▷ q)
    {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} (p.vcomp q) (p.vcomp q)))
    (b : Scheme.{u}ᵒᵖ) :
    CategoricalPullback (δ_q.app ⟨b⟩).toFunctor
        ((t.vcomp (twoFibreProductSquareMap p q)).app ⟨b⟩).toFunctor ≌
      CategoricalPullback ((twoFibreProductDiagMap.{u + 1, u, u + 1} p q).app ⟨b⟩).toFunctor
        (t.app ⟨b⟩).toFunctor := by
  let ι := twoFibreProductDiagMap.{u + 1, u, u + 1} p q
  let pp := twoFibreProductSquareMap p q
  let t' := t.vcomp pp
  have hq_coh_pt : ∀ y : Y.toSchPseudofunctor.obj ⟨b⟩,
      (q.app ⟨b⟩).toFunctor.map ((eA_q.hom.as.app ⟨b⟩).toNatTrans.app y) =
        ((δ_q.app ⟨b⟩).toFunctor.obj y).iso.hom ≫
          (q.app ⟨b⟩).toFunctor.map ((eB_q.hom.as.app ⟨b⟩).toNatTrans.app y) := by
    intro y
    have h := congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app y) hcoh_q
    simpa [twoFibreProductComm, TauCeti.Stack.twoFiberProduct.fst, TauCeti.Stack.twoFiberProduct.snd] using h
  have hA_hom : ∀ y : Y.toSchPseudofunctor.obj ⟨b⟩,
      (eA_q.hom.as.app ⟨b⟩).toNatTrans.app y ≫ (eA_q.inv.as.app ⟨b⟩).toNatTrans.app y = 𝟙 _ :=
    fun y => congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app y) eA_q.hom_inv_id
  have hA_inv : ∀ y : Y.toSchPseudofunctor.obj ⟨b⟩,
      (eA_q.inv.as.app ⟨b⟩).toNatTrans.app y ≫ (eA_q.hom.as.app ⟨b⟩).toNatTrans.app y = 𝟙 _ :=
    fun y => congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app y) eA_q.inv_hom_id
  have hB_hom : ∀ y : Y.toSchPseudofunctor.obj ⟨b⟩,
      (eB_q.hom.as.app ⟨b⟩).toNatTrans.app y ≫ (eB_q.inv.as.app ⟨b⟩).toNatTrans.app y = 𝟙 _ :=
    fun y => congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app y) eB_q.hom_inv_id
  have hB_inv : ∀ y : Y.toSchPseudofunctor.obj ⟨b⟩,
      (eB_q.inv.as.app ⟨b⟩).toNatTrans.app y ≫ (eB_q.hom.as.app ⟨b⟩).toNatTrans.app y = 𝟙 _ :=
    fun y => congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app y) eB_q.inv_hom_id
  let eA_iso (y : Y.toSchPseudofunctor.obj ⟨b⟩) : ((δ_q.app ⟨b⟩).toFunctor.obj y).fst ≅ y :=
    ⟨(eA_q.hom.as.app ⟨b⟩).toNatTrans.app y, (eA_q.inv.as.app ⟨b⟩).toNatTrans.app y,
      hA_hom y, hA_inv y⟩
  let eB_iso (y : Y.toSchPseudofunctor.obj ⟨b⟩) : ((δ_q.app ⟨b⟩).toFunctor.obj y).snd ≅ y :=
    ⟨(eB_q.hom.as.app ⟨b⟩).toNatTrans.app y, (eB_q.inv.as.app ⟨b⟩).toNatTrans.app y,
      hB_hom y, hB_inv y⟩
  let α₁ (z : CategoricalPullback (δ_q.app ⟨b⟩).toFunctor (t'.app ⟨b⟩).toFunctor) :
      z.fst ≅ (p.app ⟨b⟩).toFunctor.obj ((t.app ⟨b⟩).toFunctor.obj z.snd).fst :=
    (eA_iso z.fst).symm ≪≫
      ⟨z.iso.hom.fst, z.iso.inv.fst,
        congrArg CategoricalPullback.Hom.fst z.iso.hom_inv_id,
        congrArg CategoricalPullback.Hom.fst z.iso.inv_hom_id⟩
  let α₂ (z : CategoricalPullback (δ_q.app ⟨b⟩).toFunctor (t'.app ⟨b⟩).toFunctor) :
      z.fst ≅ (p.app ⟨b⟩).toFunctor.obj ((t.app ⟨b⟩).toFunctor.obj z.snd).snd :=
    (eB_iso z.fst).symm ≪≫
      ⟨z.iso.hom.snd, z.iso.inv.snd,
        congrArg CategoricalPullback.Hom.snd z.iso.hom_inv_id,
        congrArg CategoricalPullback.Hom.snd z.iso.inv_hom_id⟩
  let α (z : CategoricalPullback (δ_q.app ⟨b⟩).toFunctor (t'.app ⟨b⟩).toFunctor) :
      (p.app ⟨b⟩).toFunctor.obj ((t.app ⟨b⟩).toFunctor.obj z.snd).fst ≅
        (p.app ⟨b⟩).toFunctor.obj ((t.app ⟨b⟩).toFunctor.obj z.snd).snd :=
    (α₁ z).symm ≪≫ α₂ z
  have hqα : ∀ z : CategoricalPullback (δ_q.app ⟨b⟩).toFunctor (t'.app ⟨b⟩).toFunctor,
      (q.app ⟨b⟩).toFunctor.map (α z).hom = ((t.app ⟨b⟩).toFunctor.obj z.snd).iso.hom := by
    intro z
    dsimp only [α, α₁, α₂, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, eA_iso, eB_iso]
    simp only [CategoryTheory.Functor.map_comp, Category.assoc]
    rw [hq_coh_pt z.fst, Category.assoc,
      ← Category.assoc ((q.app ⟨b⟩).toFunctor.map ((eB_q.hom.as.app ⟨b⟩).toNatTrans.app z.fst)),
      ← CategoryTheory.Functor.map_comp, hB_hom z.fst,
      CategoryTheory.Functor.map_id, Category.id_comp]
    have hw : (q.app ⟨b⟩).toFunctor.map z.iso.hom.fst ≫ ((t.app ⟨b⟩).toFunctor.obj z.snd).iso.hom =
        ((δ_q.app ⟨b⟩).toFunctor.obj z.fst).iso.hom ≫ (q.app ⟨b⟩).toFunctor.map z.iso.hom.snd :=
      z.iso.hom.w
    rw [← hw, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
      show z.iso.inv.fst ≫ z.iso.hom.fst = 𝟙 _ from
        congrArg CategoricalPullback.Hom.fst z.iso.inv_hom_id]
    erw [CategoryTheory.Functor.map_id, Category.id_comp]
  have hα₁_nat : ∀ {z₁ z₂ : CategoricalPullback (δ_q.app ⟨b⟩).toFunctor (t'.app ⟨b⟩).toFunctor}
      (k : z₁ ⟶ z₂),
      k.fst ≫ (α₁ z₂).hom =
        (α₁ z₁).hom ≫ (p.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map k.snd).fst := by
    intro z₁ z₂ k
    have hA : ((δ_q.app ⟨b⟩).toFunctor.map k.fst).fst ≫ (eA_q.hom.as.app ⟨b⟩).toNatTrans.app z₂.fst =
        (eA_q.hom.as.app ⟨b⟩).toNatTrans.app z₁.fst ≫ k.fst :=
      (eA_q.hom.as.app ⟨b⟩).toNatTrans.naturality k.fst
    have hkw₁ : ((δ_q.app ⟨b⟩).toFunctor.map k.fst).fst ≫ z₂.iso.hom.fst =
        z₁.iso.hom.fst ≫ (p.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map k.snd).fst :=
      congrArg CategoricalPullback.Hom.fst k.w
    dsimp only [α₁, Iso.trans_hom, Iso.symm_hom, eA_iso]
    calc k.fst ≫ (eA_q.inv.as.app ⟨b⟩).toNatTrans.app z₂.fst ≫ z₂.iso.hom.fst
        = (eA_q.inv.as.app ⟨b⟩).toNatTrans.app z₁.fst ≫
            ((eA_q.hom.as.app ⟨b⟩).toNatTrans.app z₁.fst ≫ k.fst) ≫
            (eA_q.inv.as.app ⟨b⟩).toNatTrans.app z₂.fst ≫ z₂.iso.hom.fst := by
          rw [← Category.assoc ((eA_q.inv.as.app ⟨b⟩).toNatTrans.app z₁.fst),
            ← Category.assoc ((eA_q.inv.as.app ⟨b⟩).toNatTrans.app z₁.fst), hA_inv z₁.fst]
          erw [Category.id_comp]
      _ = (eA_q.inv.as.app ⟨b⟩).toNatTrans.app z₁.fst ≫
            ((δ_q.app ⟨b⟩).toFunctor.map k.fst).fst ≫
            ((eA_q.hom.as.app ⟨b⟩).toNatTrans.app z₂.fst ≫
              (eA_q.inv.as.app ⟨b⟩).toNatTrans.app z₂.fst) ≫ z₂.iso.hom.fst := by
          rw [← hA]; simp only [Category.assoc]
      _ = (eA_q.inv.as.app ⟨b⟩).toNatTrans.app z₁.fst ≫
            (((δ_q.app ⟨b⟩).toFunctor.map k.fst).fst ≫ z₂.iso.hom.fst) := by
          rw [hA_hom z₂.fst]; erw [Category.id_comp]
      _ = _ := by rw [hkw₁, Category.assoc]
  have hα₂_nat : ∀ {z₁ z₂ : CategoricalPullback (δ_q.app ⟨b⟩).toFunctor (t'.app ⟨b⟩).toFunctor}
      (k : z₁ ⟶ z₂),
      k.fst ≫ (α₂ z₂).hom =
        (α₂ z₁).hom ≫ (p.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map k.snd).snd := by
    intro z₁ z₂ k
    have hB : ((δ_q.app ⟨b⟩).toFunctor.map k.fst).snd ≫ (eB_q.hom.as.app ⟨b⟩).toNatTrans.app z₂.fst =
        (eB_q.hom.as.app ⟨b⟩).toNatTrans.app z₁.fst ≫ k.fst :=
      (eB_q.hom.as.app ⟨b⟩).toNatTrans.naturality k.fst
    have hkw₂ : ((δ_q.app ⟨b⟩).toFunctor.map k.fst).snd ≫ z₂.iso.hom.snd =
        z₁.iso.hom.snd ≫ (p.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map k.snd).snd :=
      congrArg CategoricalPullback.Hom.snd k.w
    dsimp only [α₂, Iso.trans_hom, Iso.symm_hom, eB_iso]
    calc k.fst ≫ (eB_q.inv.as.app ⟨b⟩).toNatTrans.app z₂.fst ≫ z₂.iso.hom.snd
        = (eB_q.inv.as.app ⟨b⟩).toNatTrans.app z₁.fst ≫
            ((eB_q.hom.as.app ⟨b⟩).toNatTrans.app z₁.fst ≫ k.fst) ≫
            (eB_q.inv.as.app ⟨b⟩).toNatTrans.app z₂.fst ≫ z₂.iso.hom.snd := by
          rw [← Category.assoc ((eB_q.inv.as.app ⟨b⟩).toNatTrans.app z₁.fst),
            ← Category.assoc ((eB_q.inv.as.app ⟨b⟩).toNatTrans.app z₁.fst), hB_inv z₁.fst]
          erw [Category.id_comp]
      _ = (eB_q.inv.as.app ⟨b⟩).toNatTrans.app z₁.fst ≫
            ((δ_q.app ⟨b⟩).toFunctor.map k.fst).snd ≫
            ((eB_q.hom.as.app ⟨b⟩).toNatTrans.app z₂.fst ≫
              (eB_q.inv.as.app ⟨b⟩).toNatTrans.app z₂.fst) ≫ z₂.iso.hom.snd := by
          rw [← hB]; simp only [Category.assoc]
      _ = (eB_q.inv.as.app ⟨b⟩).toNatTrans.app z₁.fst ≫
            (((δ_q.app ⟨b⟩).toFunctor.map k.fst).snd ≫ z₂.iso.hom.snd) := by
          rw [hB_hom z₂.fst]; erw [Category.id_comp]
      _ = _ := by rw [hkw₂, Category.assoc]
  let E : CategoricalPullback (δ_q.app ⟨b⟩).toFunctor (t'.app ⟨b⟩).toFunctor ⥤
      CategoricalPullback (ι.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
    { obj := fun z =>
        ⟨⟨((t.app ⟨b⟩).toFunctor.obj z.snd).fst, ((t.app ⟨b⟩).toFunctor.obj z.snd).snd, α z⟩,
          z.snd,
          CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
            dsimp only [Iso.refl_hom, ι, twoFibreProductDiagMap, CategoryTheory.Functor.mapIso_hom]
            erw [CategoryTheory.Functor.map_id, Category.id_comp, CategoryTheory.Functor.map_id,
              Category.comp_id]
            exact (hqα z).symm)⟩
      map := fun {z₁ z₂} k =>
        ⟨⟨((t.app ⟨b⟩).toFunctor.map k.snd).fst, ((t.app ⟨b⟩).toFunctor.map k.snd).snd, by
          dsimp only [α, Iso.trans_hom, Iso.symm_hom]
          calc (p.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map k.snd).fst ≫
                (α₁ z₂).inv ≫ (α₂ z₂).hom
              = (α₁ z₁).inv ≫ ((α₁ z₁).hom ≫
                  (p.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map k.snd).fst) ≫
                  (α₁ z₂).inv ≫ (α₂ z₂).hom := by
                rw [← Category.assoc (α₁ z₁).inv, ← Category.assoc (α₁ z₁).inv, Iso.inv_hom_id,
                  Category.id_comp]
            _ = (α₁ z₁).inv ≫ (k.fst ≫ (α₁ z₂).hom) ≫ (α₁ z₂).inv ≫ (α₂ z₂).hom := by
                rw [← hα₁_nat k]
            _ = (α₁ z₁).inv ≫ k.fst ≫ (α₂ z₂).hom := by
                rw [Category.assoc, ← Category.assoc (α₁ z₂).hom,
                  Iso.hom_inv_id, Category.id_comp]
            _ = _ := by rw [hα₂_nat k, Category.assoc]⟩,
          k.snd,
          by apply CategoricalPullback.hom_ext <;>
              exact (Category.comp_id _).trans (Category.id_comp _).symm⟩
      map_id := fun z => by
        apply CategoricalPullback.hom_ext
        · apply CategoricalPullback.hom_ext
          · exact congrArg (fun m => m.fst) ((t.app ⟨b⟩).toFunctor.map_id z.snd)
          · exact congrArg (fun m => m.snd) ((t.app ⟨b⟩).toFunctor.map_id z.snd)
        · rfl
      map_comp := fun k₁ k₂ => by
        apply CategoricalPullback.hom_ext
        · apply CategoricalPullback.hom_ext
          · exact congrArg (fun m => m.fst) ((t.app ⟨b⟩).toFunctor.map_comp k₁.snd k₂.snd)
          · exact congrArg (fun m => m.snd) ((t.app ⟨b⟩).toFunctor.map_comp k₁.snd k₂.snd)
        · rfl }
  let E_inv : CategoricalPullback (ι.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ⥤
      CategoricalPullback (δ_q.app ⟨b⟩).toFunctor (t'.app ⟨b⟩).toFunctor :=
    { obj := fun w =>
        ⟨(p.app ⟨b⟩).toFunctor.obj w.fst.fst, w.snd,
          CategoricalPullback.mkIso
            (eA_iso ((p.app ⟨b⟩).toFunctor.obj w.fst.fst) ≪≫
              (p.app ⟨b⟩).toFunctor.mapIso
                ⟨w.iso.hom.fst, w.iso.inv.fst,
                  congrArg CategoricalPullback.Hom.fst w.iso.hom_inv_id,
                  congrArg CategoricalPullback.Hom.fst w.iso.inv_hom_id⟩)
            (eB_iso ((p.app ⟨b⟩).toFunctor.obj w.fst.fst) ≪≫ w.fst.iso ≪≫
              (p.app ⟨b⟩).toFunctor.mapIso
                ⟨w.iso.hom.snd, w.iso.inv.snd,
                  congrArg CategoricalPullback.Hom.snd w.iso.hom_inv_id,
                  congrArg CategoricalPullback.Hom.snd w.iso.inv_hom_id⟩)
            (by
              dsimp only [Iso.trans_hom, CategoryTheory.Functor.mapIso_hom, eA_iso, eB_iso,
                t', pp, twoFibreProductSquareMap]
              simp only [CategoryTheory.Functor.map_comp, Category.assoc]
              erw [hq_coh_pt ((p.app ⟨b⟩).toFunctor.obj w.fst.fst), Category.assoc]
              have hww : (q.app ⟨b⟩).toFunctor.map ((p.app ⟨b⟩).toFunctor.map w.iso.hom.fst) ≫
                  ((t.app ⟨b⟩).toFunctor.obj w.snd).iso.hom =
                  (q.app ⟨b⟩).toFunctor.map w.fst.iso.hom ≫
                    (q.app ⟨b⟩).toFunctor.map ((p.app ⟨b⟩).toFunctor.map w.iso.hom.snd) :=
                w.iso.hom.w
              erw [hww])⟩
      map := fun {w₁ w₂} k =>
        ⟨(p.app ⟨b⟩).toFunctor.map k.fst.fst, k.snd, by
          have hA : ((δ_q.app ⟨b⟩).toFunctor.map ((p.app ⟨b⟩).toFunctor.map k.fst.fst)).fst ≫
              (eA_q.hom.as.app ⟨b⟩).toNatTrans.app ((p.app ⟨b⟩).toFunctor.obj w₂.fst.fst) =
              (eA_q.hom.as.app ⟨b⟩).toNatTrans.app ((p.app ⟨b⟩).toFunctor.obj w₁.fst.fst) ≫
                (p.app ⟨b⟩).toFunctor.map k.fst.fst :=
            (eA_q.hom.as.app ⟨b⟩).toNatTrans.naturality ((p.app ⟨b⟩).toFunctor.map k.fst.fst)
          have hB : ((δ_q.app ⟨b⟩).toFunctor.map ((p.app ⟨b⟩).toFunctor.map k.fst.fst)).snd ≫
              (eB_q.hom.as.app ⟨b⟩).toNatTrans.app ((p.app ⟨b⟩).toFunctor.obj w₂.fst.fst) =
              (eB_q.hom.as.app ⟨b⟩).toNatTrans.app ((p.app ⟨b⟩).toFunctor.obj w₁.fst.fst) ≫
                (p.app ⟨b⟩).toFunctor.map k.fst.fst :=
            (eB_q.hom.as.app ⟨b⟩).toNatTrans.naturality ((p.app ⟨b⟩).toFunctor.map k.fst.fst)
          have hkw₁ : k.fst.fst ≫ w₂.iso.hom.fst =
              w₁.iso.hom.fst ≫ ((t.app ⟨b⟩).toFunctor.map k.snd).fst :=
            congrArg CategoricalPullback.Hom.fst k.w
          have hkw₂ : k.fst.snd ≫ w₂.iso.hom.snd =
              w₁.iso.hom.snd ≫ ((t.app ⟨b⟩).toFunctor.map k.snd).snd :=
            congrArg CategoricalPullback.Hom.snd k.w
          apply CategoricalPullback.hom_ext
          · change ((δ_q.app ⟨b⟩).toFunctor.map ((p.app ⟨b⟩).toFunctor.map k.fst.fst)).fst ≫
                ((eA_q.hom.as.app ⟨b⟩).toNatTrans.app ((p.app ⟨b⟩).toFunctor.obj w₂.fst.fst) ≫
                  (p.app ⟨b⟩).toFunctor.map w₂.iso.hom.fst) =
              ((eA_q.hom.as.app ⟨b⟩).toNatTrans.app ((p.app ⟨b⟩).toFunctor.obj w₁.fst.fst) ≫
                  (p.app ⟨b⟩).toFunctor.map w₁.iso.hom.fst) ≫
                (p.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map k.snd).fst
            rw [← Category.assoc, hA, Category.assoc, ← CategoryTheory.Functor.map_comp,
              hkw₁, CategoryTheory.Functor.map_comp, Category.assoc]
          · change ((δ_q.app ⟨b⟩).toFunctor.map ((p.app ⟨b⟩).toFunctor.map k.fst.fst)).snd ≫
                ((eB_q.hom.as.app ⟨b⟩).toNatTrans.app ((p.app ⟨b⟩).toFunctor.obj w₂.fst.fst) ≫
                  w₂.fst.iso.hom ≫ (p.app ⟨b⟩).toFunctor.map w₂.iso.hom.snd) =
              ((eB_q.hom.as.app ⟨b⟩).toNatTrans.app ((p.app ⟨b⟩).toFunctor.obj w₁.fst.fst) ≫
                  w₁.fst.iso.hom ≫ (p.app ⟨b⟩).toFunctor.map w₁.iso.hom.snd) ≫
                (p.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map k.snd).snd
            rw [← Category.assoc, hB, Category.assoc, ← Category.assoc _ w₂.fst.iso.hom,
              k.fst.w, Category.assoc, ← CategoryTheory.Functor.map_comp,
              hkw₂, CategoryTheory.Functor.map_comp, Category.assoc, Category.assoc]⟩
      map_id := fun w => by
        apply CategoricalPullback.hom_ext
        · exact (p.app ⟨b⟩).toFunctor.map_id w.fst.fst
        · rfl
      map_comp := fun k₁ k₂ => by
        apply CategoricalPullback.hom_ext
        · exact (p.app ⟨b⟩).toFunctor.map_comp k₁.fst.fst k₂.fst.fst
        · rfl }
  refine CategoryTheory.Equivalence.mk E E_inv ?_ ?_
  · refine NatIso.ofComponents
      (fun z => CategoricalPullback.mkIso (α₁ z) (Iso.refl z.snd) (by
        have hA : ((δ_q.app ⟨b⟩).toFunctor.map (α₁ z).hom).fst ≫
            (eA_q.hom.as.app ⟨b⟩).toNatTrans.app _ =
            (eA_q.hom.as.app ⟨b⟩).toNatTrans.app z.fst ≫ (α₁ z).hom :=
          (eA_q.hom.as.app ⟨b⟩).toNatTrans.naturality (α₁ z).hom
        have hB : ((δ_q.app ⟨b⟩).toFunctor.map (α₁ z).hom).snd ≫
            (eB_q.hom.as.app ⟨b⟩).toNatTrans.app _ =
            (eB_q.hom.as.app ⟨b⟩).toNatTrans.app z.fst ≫ (α₁ z).hom :=
          (eB_q.hom.as.app ⟨b⟩).toNatTrans.naturality (α₁ z).hom
        apply CategoricalPullback.hom_ext
        · change ((δ_q.app ⟨b⟩).toFunctor.map (α₁ z).hom).fst ≫
              ((eA_q.hom.as.app ⟨b⟩).toNatTrans.app _ ≫ (p.app ⟨b⟩).toFunctor.map (𝟙 _)) =
            z.iso.hom.fst ≫ (p.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map (𝟙 z.snd)).fst
          erw [CategoryTheory.Functor.map_id, Category.comp_id,
            show ((t.app ⟨b⟩).toFunctor.map (𝟙 z.snd)).fst = 𝟙 _ from
              congrArg CategoricalPullback.Hom.fst ((t.app ⟨b⟩).toFunctor.map_id z.snd),
            CategoryTheory.Functor.map_id, Category.comp_id, hA]
          dsimp only [α₁, Iso.trans_hom, Iso.symm_hom, eA_iso]
          erw [← Category.assoc, hA_hom z.fst, Category.id_comp]
        · change ((δ_q.app ⟨b⟩).toFunctor.map (α₁ z).hom).snd ≫
              ((eB_q.hom.as.app ⟨b⟩).toNatTrans.app _ ≫ (α z).hom ≫ (p.app ⟨b⟩).toFunctor.map (𝟙 _)) =
            z.iso.hom.snd ≫ (p.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map (𝟙 z.snd)).snd
          erw [CategoryTheory.Functor.map_id, Category.comp_id,
            show ((t.app ⟨b⟩).toFunctor.map (𝟙 z.snd)).snd = 𝟙 _ from
              congrArg CategoricalPullback.Hom.snd ((t.app ⟨b⟩).toFunctor.map_id z.snd),
            CategoryTheory.Functor.map_id, Category.comp_id, ← Category.assoc, hB, Category.assoc]
          dsimp only [α, α₁, α₂, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
            eA_iso, eB_iso]
          simp only [Category.assoc]
          erw [← Category.assoc z.iso.hom.fst,
            show z.iso.hom.fst ≫ z.iso.inv.fst = 𝟙 _ from
              congrArg CategoricalPullback.Hom.fst z.iso.hom_inv_id,
            Category.id_comp, ← Category.assoc ((eA_q.inv.as.app ⟨b⟩).toNatTrans.app z.fst),
            hA_inv z.fst, Category.id_comp,
            ← Category.assoc ((eB_q.hom.as.app ⟨b⟩).toNatTrans.app z.fst), hB_hom z.fst,
            Category.id_comp]))
      (fun {z₁ z₂} k => by
        apply CategoricalPullback.hom_ext
        · exact hα₁_nat k
        · exact (Category.comp_id _).trans (Category.id_comp _).symm)
  · refine NatIso.ofComponents
      (fun w => CategoricalPullback.mkIso
        (CategoricalPullback.mkIso
          ⟨w.iso.inv.fst, w.iso.hom.fst,
            congrArg CategoricalPullback.Hom.fst w.iso.inv_hom_id,
            congrArg CategoricalPullback.Hom.fst w.iso.hom_inv_id⟩
          ⟨w.iso.inv.snd, w.iso.hom.snd,
            congrArg CategoricalPullback.Hom.snd w.iso.inv_hom_id,
            congrArg CategoricalPullback.Hom.snd w.iso.hom_inv_id⟩
          (by
            dsimp only [E, E_inv, α, α₁, α₂, eA_iso, eB_iso, CategoricalPullback.mkIso,
              Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
              CategoryTheory.Functor.id_obj, CategoryTheory.Functor.comp_obj,
              CategoryTheory.Functor.mapIso_hom, CategoryTheory.Functor.mapIso_inv]
            simp only [Category.assoc]
            erw [← Category.assoc ((eA_q.inv.as.app ⟨b⟩).toNatTrans.app _),
              hA_inv ((p.app ⟨b⟩).toFunctor.obj w.fst.fst), Category.id_comp,
              ← Category.assoc ((eB_q.inv.as.app ⟨b⟩).toNatTrans.app _),
              hB_inv ((p.app ⟨b⟩).toFunctor.obj w.fst.fst), Category.id_comp,
              ← CategoryTheory.Functor.map_comp,
              show w.iso.hom.snd ≫ w.iso.inv.snd = 𝟙 _ from
                congrArg CategoricalPullback.Hom.snd w.iso.hom_inv_id,
              CategoryTheory.Functor.map_id, Category.comp_id]))
        (Iso.refl w.snd)
        (by
          apply CategoricalPullback.hom_ext
          · change w.iso.inv.fst ≫ w.iso.hom.fst = 𝟙 _ ≫ ((t.app ⟨b⟩).toFunctor.map (𝟙 w.snd)).fst
            rw [Category.id_comp, show ((t.app ⟨b⟩).toFunctor.map (𝟙 w.snd)).fst = 𝟙 _ from
              congrArg CategoricalPullback.Hom.fst ((t.app ⟨b⟩).toFunctor.map_id w.snd)]
            exact congrArg CategoricalPullback.Hom.fst w.iso.inv_hom_id
          · change w.iso.inv.snd ≫ w.iso.hom.snd = 𝟙 _ ≫ ((t.app ⟨b⟩).toFunctor.map (𝟙 w.snd)).snd
            rw [Category.id_comp, show ((t.app ⟨b⟩).toFunctor.map (𝟙 w.snd)).snd = 𝟙 _ from
              congrArg CategoricalPullback.Hom.snd ((t.app ⟨b⟩).toFunctor.map_id w.snd)]
            exact congrArg CategoricalPullback.Hom.snd w.iso.inv_hom_id))
      (fun {w₁ w₂} k => by
        apply CategoricalPullback.hom_ext
        · apply CategoricalPullback.hom_ext
          · have hkw₁ : k.fst.fst ≫ w₂.iso.hom.fst =
                w₁.iso.hom.fst ≫ ((t.app ⟨b⟩).toFunctor.map k.snd).fst :=
              congrArg CategoricalPullback.Hom.fst k.w
            calc ((t.app ⟨b⟩).toFunctor.map k.snd).fst ≫ w₂.iso.inv.fst
                = w₁.iso.inv.fst ≫ (w₁.iso.hom.fst ≫ ((t.app ⟨b⟩).toFunctor.map k.snd).fst) ≫
                    w₂.iso.inv.fst := by
                  rw [← Category.assoc w₁.iso.inv.fst, ← Category.assoc w₁.iso.inv.fst,
                    show w₁.iso.inv.fst ≫ w₁.iso.hom.fst = 𝟙 _ from
                      congrArg CategoricalPullback.Hom.fst w₁.iso.inv_hom_id,
                    Category.id_comp]
              _ = w₁.iso.inv.fst ≫ (k.fst.fst ≫ w₂.iso.hom.fst) ≫ w₂.iso.inv.fst := by
                  rw [← hkw₁]
              _ = _ := by
                  rw [Category.assoc,
                    show w₂.iso.hom.fst ≫ w₂.iso.inv.fst = 𝟙 _ from
                      congrArg CategoricalPullback.Hom.fst w₂.iso.hom_inv_id]
                  erw [Category.comp_id]; rfl
          · have hkw₂ : k.fst.snd ≫ w₂.iso.hom.snd =
                w₁.iso.hom.snd ≫ ((t.app ⟨b⟩).toFunctor.map k.snd).snd :=
              congrArg CategoricalPullback.Hom.snd k.w
            calc ((t.app ⟨b⟩).toFunctor.map k.snd).snd ≫ w₂.iso.inv.snd
                = w₁.iso.inv.snd ≫ (w₁.iso.hom.snd ≫ ((t.app ⟨b⟩).toFunctor.map k.snd).snd) ≫
                    w₂.iso.inv.snd := by
                  rw [← Category.assoc w₁.iso.inv.snd, ← Category.assoc w₁.iso.inv.snd,
                    show w₁.iso.inv.snd ≫ w₁.iso.hom.snd = 𝟙 _ from
                      congrArg CategoricalPullback.Hom.snd w₁.iso.inv_hom_id,
                    Category.id_comp]
              _ = w₁.iso.inv.snd ≫ (k.fst.snd ≫ w₂.iso.hom.snd) ≫ w₂.iso.inv.snd := by
                  rw [← hkw₂]
              _ = _ := by
                  rw [Category.assoc,
                    show w₂.iso.hom.snd ≫ w₂.iso.inv.snd = 𝟙 _ from
                      congrArg CategoricalPullback.Hom.snd w₂.iso.hom_inv_id]
                  erw [Category.comp_id]; rfl
        · exact (Category.comp_id _).trans (Category.id_comp _).symm)

set_option backward.isDefEq.respectTransparency false in
/-- Properness of `twoFibreProductDiagMap p q : X ×_Y X ⟶ X ×_Z X`, obtained by base change from
the proper relative diagonal `δ_q : Y ⟶ Y ×_Z Y`. -/
theorem twoFibreProductDiagMap_isProperStack {X Y Z : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom X Y) (q : StackInGroupoids.Hom Y Z)
    (δ_q : Y.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} q q)
    (eA_q : δ_q ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q q ≅ 𝟙 Y.toSchPseudofunctor)
    (eB_q : δ_q ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q q ≅ 𝟙 Y.toSchPseudofunctor)
    (hcoh_q : eA_q.hom ▷ q = (α_ δ_q (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q q) q).hom ≫
      δ_q ◁ (twoFibreProductComm.{u, u + 1} q q).hom ≫
        (α_ δ_q (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q q) q).inv ≫ eB_q.hom ▷ q)
    (hprop_q : IsProperStack δ_q) :
    IsProperStack (twoFibreProductDiagMap.{u + 1, u, u + 1} p q) := by
  let r := p.vcomp q
  let ι := twoFibreProductDiagMap.{u + 1, u, u + 1} p q
  refine ⟨fun T => (twoFibreProductStack p p).isGroupoid T,
    fun T => (twoFibreProductStack r r).isGroupoid T, ?_⟩
  intro T t
  let pp := twoFibreProductSquareMap p q
  let t' : (schemeStack T).toSchPseudofunctor.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} q q) := t.vcomp pp
  obtain ⟨R, hR⟩ := hprop_q.2.2 T t'
  let E (b : Scheme.{u}ᵒᵖ) := (diagPullbackEquiv p q δ_q eA_q eB_q hcoh_q t b).functor
  let nat_E {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') :
      TauCeti.Stack.twoFiberProduct.map.{u + 1, u} δ_q t' u ⋙ E b' ≅ E b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} ι t u :=
    NatIso.ofComponents
      (fun z => CategoricalPullback.mkIso
        (CategoricalPullback.mkIso
          ⟨((t.naturality u.toLoc).hom.toNatTrans.app z.snd).fst,
            ((t.naturality u.toLoc).inv.toNatTrans.app z.snd).fst,
            congrArg CategoricalPullback.Hom.fst
              (Cat.Hom.hom_inv_id_toNatTrans_app (t.naturality u.toLoc) z.snd),
            congrArg CategoricalPullback.Hom.fst
              (Cat.Hom.inv_hom_id_toNatTrans_app (t.naturality u.toLoc) z.snd)⟩
          ⟨((t.naturality u.toLoc).hom.toNatTrans.app z.snd).snd,
            ((t.naturality u.toLoc).inv.toNatTrans.app z.snd).snd,
            congrArg CategoricalPullback.Hom.snd
              (Cat.Hom.hom_inv_id_toNatTrans_app (t.naturality u.toLoc) z.snd),
            congrArg CategoricalPullback.Hom.snd
              (Cat.Hom.inv_hom_id_toNatTrans_app (t.naturality u.toLoc) z.snd)⟩
          (by
            have hA_nat : ((δ_q.naturality u.toLoc).hom.toNatTrans.app z.fst).fst ≫
                (Y.toSchPseudofunctor.map u.toLoc).toFunctor.map
                  ((eA_q.hom.as.app ⟨b⟩).toNatTrans.app z.fst) =
                (eA_q.hom.as.app ⟨b'⟩).toNatTrans.app
                  ((Y.toSchPseudofunctor.map u.toLoc).toFunctor.obj z.fst) := by
              have h := (congrArg (fun m => m.toNatTrans.app z.fst) (eA_q.hom.as.naturality u.toLoc)).symm
              simp [TauCeti.Stack.twoFiberProduct.fst] at h
              erw [Category.comp_id] at h
              exact h
            have hB_nat : ((δ_q.naturality u.toLoc).hom.toNatTrans.app z.fst).snd ≫
                (Y.toSchPseudofunctor.map u.toLoc).toFunctor.map
                  ((eB_q.hom.as.app ⟨b⟩).toNatTrans.app z.fst) =
                (eB_q.hom.as.app ⟨b'⟩).toNatTrans.app
                  ((Y.toSchPseudofunctor.map u.toLoc).toFunctor.obj z.fst) := by
              have h := (congrArg (fun m => m.toNatTrans.app z.fst) (eB_q.hom.as.naturality u.toLoc)).symm
              simp [TauCeti.Stack.twoFiberProduct.snd] at h
              erw [Category.comp_id] at h
              exact h
            have hA_hom_b : (eA_q.hom.as.app ⟨b⟩).toNatTrans.app z.fst ≫
                (eA_q.inv.as.app ⟨b⟩).toNatTrans.app z.fst = 𝟙 _ :=
              congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app z.fst) eA_q.hom_inv_id
            have hA_inv_b' : (eA_q.inv.as.app ⟨b'⟩).toNatTrans.app
                  ((Y.toSchPseudofunctor.map u.toLoc).toFunctor.obj z.fst) ≫
                (eA_q.hom.as.app ⟨b'⟩).toNatTrans.app
                  ((Y.toSchPseudofunctor.map u.toLoc).toFunctor.obj z.fst) = 𝟙 _ :=
              congrArg (fun m => (m.as.app ⟨b'⟩).toNatTrans.app
                ((Y.toSchPseudofunctor.map u.toLoc).toFunctor.obj z.fst)) eA_q.inv_hom_id
            have hA_hom_b' : (eA_q.hom.as.app ⟨b'⟩).toNatTrans.app
                  ((Y.toSchPseudofunctor.map u.toLoc).toFunctor.obj z.fst) ≫
                (eA_q.inv.as.app ⟨b'⟩).toNatTrans.app
                  ((Y.toSchPseudofunctor.map u.toLoc).toFunctor.obj z.fst) = 𝟙 _ :=
              congrArg (fun m => (m.as.app ⟨b'⟩).toNatTrans.app
                ((Y.toSchPseudofunctor.map u.toLoc).toFunctor.obj z.fst)) eA_q.hom_inv_id
            have hB_hom_b : (eB_q.hom.as.app ⟨b⟩).toNatTrans.app z.fst ≫
                (eB_q.inv.as.app ⟨b⟩).toNatTrans.app z.fst = 𝟙 _ :=
              congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app z.fst) eB_q.hom_inv_id
            have hB_inv_b' : (eB_q.inv.as.app ⟨b'⟩).toNatTrans.app
                  ((Y.toSchPseudofunctor.map u.toLoc).toFunctor.obj z.fst) ≫
                (eB_q.hom.as.app ⟨b'⟩).toNatTrans.app
                  ((Y.toSchPseudofunctor.map u.toLoc).toFunctor.obj z.fst) = 𝟙 _ :=
              congrArg (fun m => (m.as.app ⟨b'⟩).toNatTrans.app
                ((Y.toSchPseudofunctor.map u.toLoc).toFunctor.obj z.fst)) eB_q.inv_hom_id
            have ht'_hom := Pseudofunctor.StrongTrans.comp_naturality_hom_app t pp u.toLoc z.snd
            have ht'_fst : ((t'.naturality u.toLoc).hom.toNatTrans.app z.snd).fst =
                (p.app ⟨b'⟩).toFunctor.map ((t.naturality u.toLoc).hom.toNatTrans.app z.snd).fst ≫
                  (p.naturality u.toLoc).hom.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj z.snd).fst :=
              congrArg CategoricalPullback.Hom.fst ht'_hom
            have ht'_snd : ((t'.naturality u.toLoc).hom.toNatTrans.app z.snd).snd =
                (p.app ⟨b'⟩).toFunctor.map ((t.naturality u.toLoc).hom.toNatTrans.app z.snd).snd ≫
                  (p.naturality u.toLoc).hom.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj z.snd).snd :=
              congrArg CategoricalPullback.Hom.snd ht'_hom
            let α₁_b : z.fst ≅ (p.app ⟨b⟩).toFunctor.obj ((t.app ⟨b⟩).toFunctor.obj z.snd).fst :=
              ⟨(eA_q.inv.as.app ⟨b⟩).toNatTrans.app z.fst ≫ z.iso.hom.fst,
                z.iso.inv.fst ≫ (eA_q.hom.as.app ⟨b⟩).toNatTrans.app z.fst,
                by rw [Category.assoc, ← Category.assoc z.iso.hom.fst,
                     show z.iso.hom.fst ≫ z.iso.inv.fst = 𝟙 _ from
                       congrArg CategoricalPullback.Hom.fst z.iso.hom_inv_id]
                   erw [Category.id_comp]
                   exact congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app z.fst) eA_q.inv_hom_id,
                by rw [Category.assoc, ← Category.assoc ((eA_q.hom.as.app ⟨b⟩).toNatTrans.app z.fst),
                     hA_hom_b]
                   erw [Category.id_comp]
                   exact congrArg CategoricalPullback.Hom.fst z.iso.inv_hom_id⟩
            let α₁_b' : (Y.toSchPseudofunctor.map u.toLoc).toFunctor.obj z.fst ≅
                (p.app ⟨b'⟩).toFunctor.obj ((t.app ⟨b'⟩).toFunctor.obj
                  (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj z.snd)).fst :=
              ⟨(eA_q.inv.as.app ⟨b'⟩).toNatTrans.app _ ≫ ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} δ_q t' u).obj z).iso.hom.fst,
                ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} δ_q t' u).obj z).iso.inv.fst ≫ (eA_q.hom.as.app ⟨b'⟩).toNatTrans.app _,
                by rw [Category.assoc, ← Category.assoc ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} δ_q t' u).obj z).iso.hom.fst,
                     show ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} δ_q t' u).obj z).iso.hom.fst ≫
                         ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} δ_q t' u).obj z).iso.inv.fst = 𝟙 _ from
                       congrArg CategoricalPullback.Hom.fst ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} δ_q t' u).obj z).iso.hom_inv_id]
                   erw [Category.id_comp]
                   exact hA_inv_b',
                by erw [Category.assoc, ← Category.assoc ((eA_q.hom.as.app ⟨b'⟩).toNatTrans.app _),
                     hA_hom_b', Category.id_comp]
                   exact congrArg CategoricalPullback.Hom.fst ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} δ_q t' u).obj z).iso.inv_hom_id⟩
            have hα₁' : α₁_b'.hom ≫ ((t'.naturality u.toLoc).hom.toNatTrans.app z.snd).fst =
                (Y.toSchPseudofunctor.map u.toLoc).toFunctor.map α₁_b.hom := by
              dsimp only [α₁_b, α₁_b']
              have hiso : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} δ_q t' u).obj z).iso.hom.fst =
                  ((δ_q.naturality u.toLoc).hom.toNatTrans.app z.fst).fst ≫
                    (Y.toSchPseudofunctor.map u.toLoc).toFunctor.map z.iso.hom.fst ≫
                    ((t'.naturality u.toLoc).inv.toNatTrans.app z.snd).fst :=
                congrArg CategoricalPullback.Hom.fst (twoFibreProduct_map_obj_iso_hom.{u, u + 1} δ_q t' u z)
              rw [hiso, Category.assoc, Category.assoc, Category.assoc,
                show ((t'.naturality u.toLoc).inv.toNatTrans.app z.snd).fst ≫
                    ((t'.naturality u.toLoc).hom.toNatTrans.app z.snd).fst = 𝟙 _ from
                  congrArg CategoricalPullback.Hom.fst
                    (Cat.Hom.inv_hom_id_toNatTrans_app (t'.naturality u.toLoc) z.snd)]
              erw [Category.comp_id]
              rw [← Category.assoc, CategoryTheory.Functor.map_comp]
              congr 1
              calc (eA_q.inv.as.app ⟨b'⟩).toNatTrans.app _ ≫ ((δ_q.naturality u.toLoc).hom.toNatTrans.app z.fst).fst
                  = (eA_q.inv.as.app ⟨b'⟩).toNatTrans.app _ ≫
                      ((δ_q.naturality u.toLoc).hom.toNatTrans.app z.fst).fst ≫
                      ((Y.toSchPseudofunctor.map u.toLoc).toFunctor.map ((eA_q.hom.as.app ⟨b⟩).toNatTrans.app z.fst) ≫
                        (Y.toSchPseudofunctor.map u.toLoc).toFunctor.map ((eA_q.inv.as.app ⟨b⟩).toNatTrans.app z.fst)) := by
                    rw [← CategoryTheory.Functor.map_comp, hA_hom_b]
                    erw [CategoryTheory.Functor.map_id, Category.comp_id]
                _ = (eA_q.inv.as.app ⟨b'⟩).toNatTrans.app _ ≫
                      ((eA_q.hom.as.app ⟨b'⟩).toNatTrans.app _) ≫
                      (Y.toSchPseudofunctor.map u.toLoc).toFunctor.map ((eA_q.inv.as.app ⟨b⟩).toNatTrans.app z.fst) := by
                    rw [← Category.assoc (((δ_q.naturality u.toLoc).hom.toNatTrans.app z.fst).fst), hA_nat]; rfl
                _ = _ := by erw [← Category.assoc, hA_inv_b', Category.id_comp]
            have hα₂' : ((eB_q.inv.as.app ⟨b'⟩).toNatTrans.app _ ≫
                  ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} δ_q t' u).obj z).iso.hom.snd) ≫
                  ((t'.naturality u.toLoc).hom.toNatTrans.app z.snd).snd =
                (Y.toSchPseudofunctor.map u.toLoc).toFunctor.map
                  ((eB_q.inv.as.app ⟨b⟩).toNatTrans.app z.fst ≫ z.iso.hom.snd) := by
              have hiso : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} δ_q t' u).obj z).iso.hom.snd =
                  ((δ_q.naturality u.toLoc).hom.toNatTrans.app z.fst).snd ≫
                    (Y.toSchPseudofunctor.map u.toLoc).toFunctor.map z.iso.hom.snd ≫
                    ((t'.naturality u.toLoc).inv.toNatTrans.app z.snd).snd :=
                congrArg CategoricalPullback.Hom.snd (twoFibreProduct_map_obj_iso_hom.{u, u + 1} δ_q t' u z)
              rw [hiso, Category.assoc, Category.assoc, Category.assoc,
                show ((t'.naturality u.toLoc).inv.toNatTrans.app z.snd).snd ≫
                    ((t'.naturality u.toLoc).hom.toNatTrans.app z.snd).snd = 𝟙 _ from
                  congrArg CategoricalPullback.Hom.snd
                    (Cat.Hom.inv_hom_id_toNatTrans_app (t'.naturality u.toLoc) z.snd)]
              erw [Category.comp_id]
              rw [← Category.assoc, CategoryTheory.Functor.map_comp]
              congr 1
              calc (eB_q.inv.as.app ⟨b'⟩).toNatTrans.app _ ≫ ((δ_q.naturality u.toLoc).hom.toNatTrans.app z.fst).snd
                  = (eB_q.inv.as.app ⟨b'⟩).toNatTrans.app _ ≫
                      ((δ_q.naturality u.toLoc).hom.toNatTrans.app z.fst).snd ≫
                      ((Y.toSchPseudofunctor.map u.toLoc).toFunctor.map ((eB_q.hom.as.app ⟨b⟩).toNatTrans.app z.fst) ≫
                        (Y.toSchPseudofunctor.map u.toLoc).toFunctor.map ((eB_q.inv.as.app ⟨b⟩).toNatTrans.app z.fst)) := by
                    rw [← CategoryTheory.Functor.map_comp, hB_hom_b]
                    erw [CategoryTheory.Functor.map_id, Category.comp_id]
                _ = (eB_q.inv.as.app ⟨b'⟩).toNatTrans.app _ ≫
                      ((eB_q.hom.as.app ⟨b'⟩).toNatTrans.app _) ≫
                      (Y.toSchPseudofunctor.map u.toLoc).toFunctor.map ((eB_q.inv.as.app ⟨b⟩).toNatTrans.app z.fst) := by
                    rw [← Category.assoc (((δ_q.naturality u.toLoc).hom.toNatTrans.app z.fst).snd), hB_nat]; rfl
                _ = _ := by erw [← Category.assoc, hB_inv_b', Category.id_comp]
            dsimp only [CategoryTheory.Functor.comp_obj, E, diagPullbackEquiv]
            erw [twoFibreProduct_map_obj_iso_hom.{u, u + 1}]
            change (p.app ⟨b'⟩).toFunctor.map ((t.naturality u.toLoc).hom.toNatTrans.app z.snd).fst ≫
                (p.naturality u.toLoc).hom.toNatTrans.app _ ≫
                (Y.toSchPseudofunctor.map u.toLoc).toFunctor.map
                  (α₁_b.inv ≫ ((eB_q.inv.as.app ⟨b⟩).toNatTrans.app z.fst ≫ z.iso.hom.snd)) ≫
                (p.naturality u.toLoc).inv.toNatTrans.app _ =
              (α₁_b'.inv ≫ ((eB_q.inv.as.app ⟨b'⟩).toNatTrans.app _ ≫
                ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} δ_q t' u).obj z).iso.hom.snd)) ≫
                (p.app ⟨b'⟩).toFunctor.map ((t.naturality u.toLoc).hom.toNatTrans.app z.snd).snd
            erw [← Category.assoc ((p.app ⟨b'⟩).toFunctor.map _), ← ht'_fst]
            have hstep : ((t'.naturality u.toLoc).hom.toNatTrans.app z.snd).fst ≫
                (Y.toSchPseudofunctor.map u.toLoc).toFunctor.map
                  (α₁_b.inv ≫ ((eB_q.inv.as.app ⟨b⟩).toNatTrans.app z.fst ≫ z.iso.hom.snd)) =
                α₁_b'.inv ≫
                  ((eB_q.inv.as.app ⟨b'⟩).toNatTrans.app _ ≫
                    ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} δ_q t' u).obj z).iso.hom.snd) ≫
                  ((t'.naturality u.toLoc).hom.toNatTrans.app z.snd).snd := by
              calc ((t'.naturality u.toLoc).hom.toNatTrans.app z.snd).fst ≫
                    (Y.toSchPseudofunctor.map u.toLoc).toFunctor.map
                      (α₁_b.inv ≫ ((eB_q.inv.as.app ⟨b⟩).toNatTrans.app z.fst ≫ z.iso.hom.snd))
                  = α₁_b'.inv ≫ (α₁_b'.hom ≫ ((t'.naturality u.toLoc).hom.toNatTrans.app z.snd).fst) ≫
                      (Y.toSchPseudofunctor.map u.toLoc).toFunctor.map α₁_b.inv ≫
                      (Y.toSchPseudofunctor.map u.toLoc).toFunctor.map
                        ((eB_q.inv.as.app ⟨b⟩).toNatTrans.app z.fst ≫ z.iso.hom.snd) := by
                    erw [CategoryTheory.Functor.map_comp, ← Category.assoc α₁_b'.inv,
                      ← Category.assoc α₁_b'.inv, Iso.inv_hom_id, Category.id_comp, Category.assoc]
                _ = α₁_b'.inv ≫
                      ((Y.toSchPseudofunctor.map u.toLoc).toFunctor.map α₁_b.hom ≫
                        (Y.toSchPseudofunctor.map u.toLoc).toFunctor.map α₁_b.inv) ≫
                      (Y.toSchPseudofunctor.map u.toLoc).toFunctor.map
                        ((eB_q.inv.as.app ⟨b⟩).toNatTrans.app z.fst ≫ z.iso.hom.snd) := by
                    rw [hα₁']; simp only [Category.assoc]
                _ = α₁_b'.inv ≫
                      (Y.toSchPseudofunctor.map u.toLoc).toFunctor.map
                        ((eB_q.inv.as.app ⟨b⟩).toNatTrans.app z.fst ≫ z.iso.hom.snd) := by
                    erw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
                      CategoryTheory.Functor.map_id, Category.id_comp]
                _ = _ := by erw [← hα₂']; rfl
            rw [← Category.assoc (((t'.naturality u.toLoc).hom.toNatTrans.app z.snd).fst),
              hstep, Category.assoc, Category.assoc, ht'_snd]
            simp only [Category.assoc]
            erw [Cat.Hom.hom_inv_id_toNatTrans_app, Category.comp_id]
            dsimp only [α₁_b']; simp only [Category.assoc]))
        (Iso.refl _)
        (by
          apply CategoricalPullback.hom_ext
          · change ((t.naturality u.toLoc).hom.toNatTrans.app z.snd).fst ≫
                ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} ι t u).obj ((E b).obj z)).iso.hom.fst =
              𝟙 _ ≫ ((t.app ⟨b'⟩).toFunctor.map (𝟙 _)).fst
            have hiso : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} ι t u).obj ((E b).obj z)).iso.hom.fst =
                𝟙 _ ≫ (X.toSchPseudofunctor.map u.toLoc).toFunctor.map (𝟙 _) ≫
                  ((t.naturality u.toLoc).inv.toNatTrans.app z.snd).fst :=
              congrArg CategoricalPullback.Hom.fst (twoFibreProduct_map_obj_iso_hom.{u, u + 1} ι t u ((E b).obj z))
            rw [hiso, Category.id_comp, CategoryTheory.Functor.map_id, Category.id_comp,
              Category.id_comp, show ((t.app ⟨b'⟩).toFunctor.map (𝟙 _)).fst = 𝟙 _ from
                congrArg CategoricalPullback.Hom.fst ((t.app ⟨b'⟩).toFunctor.map_id _)]
            exact congrArg CategoricalPullback.Hom.fst
              (Cat.Hom.hom_inv_id_toNatTrans_app (t.naturality u.toLoc) z.snd)
          · change ((t.naturality u.toLoc).hom.toNatTrans.app z.snd).snd ≫
                ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} ι t u).obj ((E b).obj z)).iso.hom.snd =
              𝟙 _ ≫ ((t.app ⟨b'⟩).toFunctor.map (𝟙 _)).snd
            have hiso : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} ι t u).obj ((E b).obj z)).iso.hom.snd =
                𝟙 _ ≫ (X.toSchPseudofunctor.map u.toLoc).toFunctor.map (𝟙 _) ≫
                  ((t.naturality u.toLoc).inv.toNatTrans.app z.snd).snd :=
              congrArg CategoricalPullback.Hom.snd (twoFibreProduct_map_obj_iso_hom.{u, u + 1} ι t u ((E b).obj z))
            rw [hiso, Category.id_comp, CategoryTheory.Functor.map_id, Category.id_comp,
              Category.id_comp, show ((t.app ⟨b'⟩).toFunctor.map (𝟙 _)).snd = 𝟙 _ from
                congrArg CategoricalPullback.Hom.snd ((t.app ⟨b'⟩).toFunctor.map_id _)]
            exact congrArg CategoricalPullback.Hom.snd
              (Cat.Hom.hom_inv_id_toNatTrans_app (t.naturality u.toLoc) z.snd)))
      (fun {z₁ z₂} k => by
        apply CategoricalPullback.hom_ext
        · apply CategoricalPullback.hom_ext
          · exact congrArg (fun m => m.fst)
              ((Cat.Hom.toNatIso (t.naturality u.toLoc)).hom.naturality k.snd)
          · exact congrArg (fun m => m.snd)
              ((Cat.Hom.toNatIso (t.naturality u.toLoc)).hom.naturality k.snd)
        · exact (Category.comp_id _).trans (Category.id_comp _).symm)
  let R' : SpaceRep ι t :=
    { space := R.space
      isAlgebraicSpace := R.isAlgebraicSpace
      equiv := fun b => R.equiv b ⋙ E b
      isEquivalence := fun b =>
        let : (R.equiv b).IsEquivalence := R.isEquivalence b
        let : (E b).IsEquivalence := (diagPullbackEquiv p q δ_q eA_q eB_q hcoh_q t b).isEquivalence_functor
        inferInstance
      naturality := fun {b b'} u =>
        (CategoryTheory.Functor.associator _ _ _).symm ≪≫
          CategoryTheory.Functor.isoWhiskerRight (R.naturality u) (E b') ≪≫
          CategoryTheory.Functor.associator _ _ _ ≪≫
          CategoryTheory.Functor.isoWhiskerLeft (R.equiv b) (nat_E u) ≪≫
          (CategoryTheory.Functor.associator _ _ _).symm }
  have hbase : R'.toBase = R.toBase := by
    ext b x; rfl
  refine ⟨R', ?_⟩
  rw [hbase]
  exact hR

set_option backward.isDefEq.respectTransparency false in
/-- Relative separatedness (properness of the relative diagonal) is preserved under composition. -/
theorem dmStackProperComposition_sep {X Y Z : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom X Y) (q : StackInGroupoids.Hom Y Z)
    (hp_sep : ∃ (δ : X.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} p p)
      (eA : δ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p p ≅ 𝟙 X.toSchPseudofunctor)
      (eB : δ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p p ≅ 𝟙 X.toSchPseudofunctor),
      eA.hom ▷ p = (α_ δ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p p) p).hom ≫
        δ ◁ (twoFibreProductComm.{u, u + 1} p p).hom ≫
          (α_ δ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p p) p).inv ≫ eB.hom ▷ p ∧
      IsProperStack δ)
    (hq_sep : ∃ (δ : Y.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} q q)
      (eA : δ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q q ≅ 𝟙 Y.toSchPseudofunctor)
      (eB : δ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q q ≅ 𝟙 Y.toSchPseudofunctor),
      eA.hom ▷ q = (α_ δ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q q) q).hom ≫
        δ ◁ (twoFibreProductComm.{u, u + 1} q q).hom ≫
          (α_ δ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q q) q).inv ≫ eB.hom ▷ q ∧
      IsProperStack δ) :
    ∃ (δ : X.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} (p.vcomp q) (p.vcomp q))
      (eA : δ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (p.vcomp q) (p.vcomp q) ≅ 𝟙 X.toSchPseudofunctor)
      (eB : δ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (p.vcomp q) (p.vcomp q) ≅ 𝟙 X.toSchPseudofunctor),
      eA.hom ▷ (p.vcomp q) =
        (α_ δ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (p.vcomp q) (p.vcomp q)) (p.vcomp q)).hom ≫
          δ ◁ (twoFibreProductComm.{u, u + 1} (p.vcomp q) (p.vcomp q)).hom ≫
            (α_ δ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (p.vcomp q) (p.vcomp q)) (p.vcomp q)).inv ≫
              eB.hom ▷ (p.vcomp q) ∧
      IsProperStack δ := by
  obtain ⟨δ_p, eA_p, eB_p, hcoh_p, hprop_p⟩ := hp_sep
  obtain ⟨δ_q, eA_q, eB_q, hcoh_q, hprop_q⟩ := hq_sep
  let r := p.vcomp q
  let ι : TauCeti.Stack.twoFiberProduct.{u + 1, u} p p ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} r r := twoFibreProductDiagMap.{u + 1, u, u + 1} p q
  let eι₁ : ι ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} r r ≅ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p p :=
    Pseudofunctor.StrongTrans.isoMk
      (fun _ => Cat.Hom.isoMk (NatIso.ofComponents (fun _ => Iso.refl _)
        (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)))
      (by
        intro a b u; ext x
        simp [ι, twoFibreProductDiagMap, TauCeti.Stack.twoFiberProduct.fst]
        erw [CategoryTheory.Functor.map_id, Category.comp_id]
        rfl)
  let eι₂ : ι ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} r r ≅ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p p :=
    Pseudofunctor.StrongTrans.isoMk
      (fun _ => Cat.Hom.isoMk (NatIso.ofComponents (fun _ => Iso.refl _)
        (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)))
      (by
        intro a b u; ext x
        simp [ι, twoFibreProductDiagMap, TauCeti.Stack.twoFiberProduct.snd]
        erw [CategoryTheory.Functor.map_id, Category.comp_id]
        rfl)
  let δ_r : X.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} r r := δ_p ≫ ι
  let eA_r : δ_r ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} r r ≅ 𝟙 X.toSchPseudofunctor :=
    α_ δ_p ι (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} r r) ≪≫ Bicategory.whiskerLeftIso δ_p eι₁ ≪≫ eA_p
  let eB_r : δ_r ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} r r ≅ 𝟙 X.toSchPseudofunctor :=
    α_ δ_p ι (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} r r) ≪≫ Bicategory.whiskerLeftIso δ_p eι₂ ≪≫ eB_p
  refine ⟨δ_r, eA_r, eB_r, ?_, ?_⟩
  · ext b x
    have hp_pt := congrArg (fun m => (m.as.app b).toNatTrans.app x) hcoh_p
    simp [twoFibreProductComm, TauCeti.Stack.twoFiberProduct.fst, TauCeti.Stack.twoFiberProduct.snd] at hp_pt
    have hq_pt : (q.app b).toFunctor.map ((p.app b).toFunctor.map ((eA_p.hom.as.app b).toNatTrans.app x)) =
        (q.app b).toFunctor.map ((δ_p.app b).toFunctor.obj x).iso.hom ≫
          (q.app b).toFunctor.map ((p.app b).toFunctor.map ((eB_p.hom.as.app b).toNatTrans.app x)) := by
      simpa only [CategoryTheory.Functor.map_comp] using congrArg (q.app b).toFunctor.map hp_pt
    simp [δ_r, eA_r, eB_r, eι₁, eι₂, ι, r, twoFibreProductDiagMap, twoFibreProductComm,
      TauCeti.Stack.twoFiberProduct.fst, TauCeti.Stack.twoFiberProduct.snd]
    erw [CategoryTheory.Functor.map_id, Category.id_comp, CategoryTheory.Functor.map_id,
      Category.id_comp]
    exact hq_pt
  · exact isProperStack_comp δ_p ι hprop_p
      (twoFibreProductDiagMap_isProperStack p q δ_q eA_q eB_q hcoh_q hprop_q)

end Helpers

end HodgeAtoms.Stack

end
