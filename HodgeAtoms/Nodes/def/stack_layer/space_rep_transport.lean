module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.isom_space
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.NatIso
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Limits CategoricalPullback
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

/-- A representation of a 2-fibre product is transported across isomorphisms of both
1-morphisms, keeping the same representing space and projections; hence the relative
isomorphism spaces are isomorphic over the test scheme. -/
@[blueprint "def.stack_layer.space_rep_transport"]
theorem spaceRep_transport_isom {G : SchPseudofunctor.{u}} {U : Scheme.{u}}
    {a b a' b' : (schemeStack U).toSchPseudofunctor ⟶ G}
    (α : a' ≅ a) (β : b' ≅ b) (P : SpaceRep a b) :
    ∃ (S' : SpaceRep a' b') (e : S'.isomSpace ≅ P.isomSpace),
      e.hom ≫ P.isomToBase = S'.isomToBase := by
  let αAt (W : Scheme.{u}ᵒᵖ) : (a'.app ⟨W⟩).toFunctor ≅ (a.app ⟨W⟩).toFunctor :=
    Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α ⟨W⟩)
  let βAt (W : Scheme.{u}ᵒᵖ) : (b'.app ⟨W⟩).toFunctor ≅ (b.app ⟨W⟩).toFunctor :=
    Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp β ⟨W⟩)
  let toTarget (W : Scheme.{u}ᵒᵖ) :
      CategoricalPullback (a.app ⟨W⟩).toFunctor (b.app ⟨W⟩).toFunctor ⥤
        CategoricalPullback (a'.app ⟨W⟩).toFunctor (b'.app ⟨W⟩).toFunctor := {
    obj := fun x => ⟨x.fst, x.snd, (αAt W).app x.fst ≪≫ x.iso ≪≫ (βAt W).symm.app x.snd⟩
    map := fun {x y} φ => ⟨φ.fst, φ.snd, by
      simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, ← Category.assoc]
      rw [(αAt W).hom.naturality φ.fst,
        Category.assoc ((αAt W).hom.app x.fst) ((a.app ⟨W⟩).toFunctor.map φ.fst) y.iso.hom,
        φ.w,
        Category.assoc ((αAt W).hom.app x.fst)
          (x.iso.hom ≫ (b.app ⟨W⟩).toFunctor.map φ.snd) ((βAt W).inv.app y.snd),
        Category.assoc x.iso.hom ((b.app ⟨W⟩).toFunctor.map φ.snd) ((βAt W).inv.app y.snd),
        (βAt W).inv.naturality φ.snd]
      simp only [Category.assoc]
    ⟩
    map_id := by intro x; apply CategoricalPullback.hom_ext <;> rfl
    map_comp := by intro x y z φ ψ; apply CategoricalPullback.hom_ext <;> rfl
  }
  let fromTarget (W : Scheme.{u}ᵒᵖ) :
      CategoricalPullback (a'.app ⟨W⟩).toFunctor (b'.app ⟨W⟩).toFunctor ⥤
        CategoricalPullback (a.app ⟨W⟩).toFunctor (b.app ⟨W⟩).toFunctor := {
    obj := fun x => ⟨x.fst, x.snd, (αAt W).symm.app x.fst ≪≫ x.iso ≪≫ (βAt W).app x.snd⟩
    map := fun {x y} φ => ⟨φ.fst, φ.snd, by
      simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, ← Category.assoc]
      rw [(αAt W).inv.naturality φ.fst,
        Category.assoc ((αAt W).inv.app x.fst) ((a'.app ⟨W⟩).toFunctor.map φ.fst) y.iso.hom,
        φ.w,
        Category.assoc ((αAt W).inv.app x.fst)
          (x.iso.hom ≫ (b'.app ⟨W⟩).toFunctor.map φ.snd) ((βAt W).hom.app y.snd),
        Category.assoc x.iso.hom ((b'.app ⟨W⟩).toFunctor.map φ.snd) ((βAt W).hom.app y.snd),
        (βAt W).hom.naturality φ.snd]
      simp only [Category.assoc]
    ⟩
    map_id := by intro x; apply CategoricalPullback.hom_ext <;> rfl
    map_comp := by intro x y z φ ψ; apply CategoricalPullback.hom_ext <;> rfl
  }
  have hEquiv (W : Scheme.{u}ᵒᵖ) : (toTarget W).IsEquivalence := by
    refine Functor.IsEquivalence.mk' (fromTarget W) ?_ ?_
    · refine NatIso.ofComponents (fun x => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_) ?_
      · simp [toTarget, fromTarget, Category.assoc,
          (show (αAt W).hom.app x.fst ≫ (αAt W).inv.app x.fst = 𝟙 _ from Iso.hom_inv_id_app _ _),
          (show (βAt W).inv.app x.snd ≫ (βAt W).hom.app x.snd = 𝟙 _ from Iso.inv_hom_id_app _ _)]
      · intro x y φ
        apply CategoricalPullback.hom_ext <;> simp [toTarget, fromTarget]
    · refine NatIso.ofComponents (fun x => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_) ?_
      · simp [toTarget, fromTarget, Category.assoc,
          (show (αAt W).inv.app x.fst ≫ (αAt W).hom.app x.fst = 𝟙 _ from Iso.inv_hom_id_app _ _),
          (show (βAt W).hom.app x.snd ≫ (βAt W).inv.app x.snd = 𝟙 _ from Iso.hom_inv_id_app _ _)]
      · intro x y φ
        apply CategoricalPullback.hom_ext <;> simp [toTarget, fromTarget]
  have hNat : ∀ {W W' : Scheme.{u}ᵒᵖ} (u : W ⟶ W'),
      TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b u ⋙ toTarget W' ≅
        toTarget W ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a' b' u := by
    intro W W' u
    refine NatIso.ofComponents (fun x => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_) ?_
    · have hα : (αAt W').hom.app (((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.obj x.fst) ≫
            (a.naturality u.toLoc).hom.toNatTrans.app x.fst =
          (a'.naturality u.toLoc).hom.toNatTrans.app x.fst ≫
            (G.map u.toLoc).toFunctor.map ((αAt W).hom.app x.fst) := by
        have hmod := congrArg (fun η => η.toNatTrans.app x.fst) (α.hom.as.naturality u.toLoc)
        dsimp at hmod
        simpa only [αAt, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom] using hmod
      have hβhom : (βAt W').inv.app (((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.obj x.snd) ≫
            (b'.naturality u.toLoc).hom.toNatTrans.app x.snd =
          (b.naturality u.toLoc).hom.toNatTrans.app x.snd ≫
            (G.map u.toLoc).toFunctor.map ((βAt W).inv.app x.snd) := by
        have hmod := congrArg (fun η => η.toNatTrans.app x.snd) (β.inv.as.naturality u.toLoc)
        dsimp at hmod
        simpa only [βAt, Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv] using hmod
      have hβ' : (b'.naturality u.toLoc).inv.toNatTrans.app x.snd ≫
            (βAt W').hom.app (((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.obj x.snd) =
          (G.map u.toLoc).toFunctor.map ((βAt W).hom.app x.snd) ≫
            (b.naturality u.toLoc).inv.toNatTrans.app x.snd := by
        rw [← cancel_epi ((b'.naturality u.toLoc).hom.toNatTrans.app x.snd)]
        have h1 : (b'.naturality u.toLoc).hom.toNatTrans.app x.snd ≫
              (G.map u.toLoc).toFunctor.map ((βAt W).hom.app x.snd) =
            (βAt W').hom.app (((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.obj x.snd) ≫
              (b.naturality u.toLoc).hom.toNatTrans.app x.snd := by
          rw [← cancel_epi ((βAt W').inv.app
            (((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.obj x.snd))]
          simp only [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
          rw [hβhom, Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app,
            CategoryTheory.Functor.map_id]
          exact Category.comp_id _
        simp only [← Category.assoc, Cat.Hom.hom_inv_id_toNatTrans_app, Category.id_comp]
        rw [h1, Category.assoc, Cat.Hom.hom_inv_id_toNatTrans_app]
        exact (Category.comp_id _).symm
      have hβ : (G.map u.toLoc).toFunctor.map ((βAt W).inv.app x.snd) ≫
            (b'.naturality u.toLoc).inv.toNatTrans.app x.snd =
          (b.naturality u.toLoc).inv.toNatTrans.app x.snd ≫
            (βAt W').inv.app (((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.obj x.snd) := by
        have stepA : (G.map u.toLoc).toFunctor.map ((βAt W).inv.app x.snd) ≫
              (b'.naturality u.toLoc).inv.toNatTrans.app x.snd =
            (G.map u.toLoc).toFunctor.map ((βAt W).inv.app x.snd) ≫
              (b'.naturality u.toLoc).inv.toNatTrans.app x.snd ≫
              (βAt W').hom.app (((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.obj x.snd) ≫
              (βAt W').inv.app (((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.obj x.snd) := by
          rw [← Category.assoc ((G.map u.toLoc).toFunctor.map ((βAt W).inv.app x.snd))
            ((b'.naturality u.toLoc).inv.toNatTrans.app x.snd)
            (((βAt W').hom.app (((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.obj x.snd)) ≫
              ((βAt W').inv.app (((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.obj x.snd)))]
          rw [Iso.hom_inv_id_app]
          exact (Category.comp_id _).symm
        rw [stepA]
        simp only [← Category.assoc]
        rw [Category.assoc ((G.map u.toLoc).toFunctor.map ((βAt W).inv.app x.snd))
            ((b'.naturality u.toLoc).inv.toNatTrans.app x.snd)
            ((βAt W').hom.app (((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.obj x.snd)),
          hβ', ← Category.assoc ((G.map u.toLoc).toFunctor.map ((βAt W).inv.app x.snd))
          ((G.map u.toLoc).toFunctor.map ((βAt W).hom.app x.snd))
          ((b.naturality u.toLoc).inv.toNatTrans.app x.snd),
          ← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp]
      have hmap_a' : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a' b' u).obj
            ((toTarget W).obj x)).iso.hom =
          (a'.naturality u.toLoc).hom.toNatTrans.app x.fst ≫
            (G.map u.toLoc).toFunctor.map ((toTarget W).obj x).iso.hom ≫
              (b'.naturality u.toLoc).inv.toNatTrans.app x.snd :=
        HodgeAtoms.Stack.twoFibreProduct_map_obj_iso_hom (f := a') (g := b') u ((toTarget W).obj x)
      have hmap_a : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b u).obj x).iso.hom =
          (a.naturality u.toLoc).hom.toNatTrans.app x.fst ≫
            (G.map u.toLoc).toFunctor.map x.iso.hom ≫
              (b.naturality u.toLoc).inv.toNatTrans.app x.snd :=
        HodgeAtoms.Stack.twoFibreProduct_map_obj_iso_hom (f := a) (g := b) u x
      change (a'.app ⟨W'⟩).toFunctor.map
            (𝟙 (((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.obj x.fst)) ≫
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a' b' u).obj ((toTarget W).obj x)).iso.hom =
        ((((αAt W').app (((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.obj x.fst)).hom ≫
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b u).obj x).iso.hom ≫
          ((βAt W').symm.app (((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.obj x.snd)).hom) ≫
        (b'.app ⟨W'⟩).toFunctor.map
          (𝟙 (((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.obj x.snd)))
      have hLeftId := congrArg (fun q => q ≫
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a' b' u).obj ((toTarget W).obj x)).iso.hom)
        ((a'.app ⟨W'⟩).toFunctor.map_id
          (((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.obj x.fst))
      have hRightId := congrArg (fun q =>
          (((αAt W').app (((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.obj x.fst)).hom ≫
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b u).obj x).iso.hom ≫
            ((βAt W').symm.app (((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.obj x.snd)).hom) ≫ q)
        ((b'.app ⟨W'⟩).toFunctor.map_id
          (((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.obj x.snd))
      refine hLeftId.trans ((Category.id_comp _).trans
        (Eq.trans (Eq.trans ?_ (Category.comp_id _).symm) hRightId.symm))
      rw [hmap_a', hmap_a]
      simp only [toTarget, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Functor.map_comp,
        Category.assoc]
      have step1 := congrArg (fun q => q ≫ ((G.map u.toLoc).toFunctor.map x.iso.hom ≫
          (G.map u.toLoc).toFunctor.map ((βAt W).inv.app x.snd) ≫
          (b'.naturality u.toLoc).inv.toNatTrans.app x.snd)) hα.symm
      simp only [Category.assoc] at step1
      rw [step1, hβ]
      exact (congrArg (fun q => (αAt W').hom.app
          (((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.obj x.fst) ≫
          (a.naturality u.toLoc).hom.toNatTrans.app x.fst ≫ q)
        (Category.assoc ((G.map u.toLoc).toFunctor.map x.iso.hom)
          ((b.naturality u.toLoc).inv.toNatTrans.app x.snd)
          ((βAt W').inv.app (((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.obj x.snd))).symm).trans
        (congrArg (fun q => (αAt W').hom.app
          (((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.obj x.fst) ≫ q)
          (Category.assoc ((a.naturality u.toLoc).hom.toNatTrans.app x.fst)
            (((G.map u.toLoc).toFunctor.map x.iso.hom) ≫
              ((b.naturality u.toLoc).inv.toNatTrans.app x.snd))
            ((βAt W').inv.app (((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.obj x.snd))).symm)
    · intro x y φ
      apply CategoricalPullback.hom_ext <;>
        exact (Category.comp_id _).trans (Category.id_comp _).symm
  let S' : SpaceRep a' b' := {
    space := P.space
    isAlgebraicSpace := P.isAlgebraicSpace
    equiv := fun W => P.equiv W ⋙ toTarget W
    isEquivalence := fun W =>
      @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ (P.isEquivalence W) (hEquiv W)
    naturality := fun {W W'} u =>
      (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (P.naturality u) _ ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (P.equiv W) (hNat u) ≪≫
        (Functor.associator _ _ _).symm
  }
  refine ⟨S', Iso.refl _, ?_⟩
  have hisom : S'.isomToBase = P.isomToBase := rfl
  rw [hisom]
  exact Category.id_comp _

end HodgeAtoms.Stack
