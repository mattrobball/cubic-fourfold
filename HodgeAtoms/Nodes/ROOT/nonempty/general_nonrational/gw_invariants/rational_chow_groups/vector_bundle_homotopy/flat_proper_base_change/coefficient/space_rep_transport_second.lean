module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.NatIso
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import HodgeAtoms.Nodes.«def».stack_layer.base_hom_property
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Limits
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Transport of a space representation along an isomorphism in its second
argument: if `e : t ≅ t'` in the hom-category of strong transformations and
`R` represents the fibre product of `q` with `t`, then the fibre product of
`q` with `t'` is represented by a space isomorphic to that of `R`, with base
projection corresponding under the isomorphism. Step of
`chart_zpart_closed_rep_space_rep`. -/
@[blueprint "space_rep_transport_second"]
theorem spaceRep_transport_second {F G : SchPseudofunctor.{u}} {T : Scheme.{u}}
    {q : F ⟶ G} {t t' : (schemeStack T).toSchPseudofunctor ⟶ G} (e : t ≅ t')
    (R : SpaceRep q t) :
    ∃ (R' : SpaceRep q t') (σ : R'.space ≅ R.space), σ.hom ≫ R.toBase = R'.toBase := by
  classical
  let eIso : @Iso _ Pseudofunctor.StrongTrans.homCategory t t' := e
  let eAt (b : Scheme.{u}ᵒᵖ) :
      (t.app ⟨b⟩).toFunctor ≅ (t'.app ⟨b⟩).toFunctor :=
    Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eIso ⟨b⟩)
  let toTarget (b : Scheme.{u}ᵒᵖ) :
      Limits.CategoricalPullback (q.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ⥤
        Limits.CategoricalPullback (q.app ⟨b⟩).toFunctor (t'.app ⟨b⟩).toFunctor := {
    obj := fun x => ⟨x.fst, x.snd, x.iso ≪≫ (eAt b).app x.snd⟩
    map := fun {x y} φ => ⟨φ.fst, φ.snd, by
      simp only [Iso.trans_hom]
      calc (q.app ⟨b⟩).toFunctor.map φ.fst ≫ (y.iso.hom ≫ ((eAt b).app y.snd).hom) =
            ((q.app ⟨b⟩).toFunctor.map φ.fst ≫ y.iso.hom) ≫ ((eAt b).app y.snd).hom :=
          (Category.assoc _ _ _).symm
        _ = (x.iso.hom ≫ (t.app ⟨b⟩).toFunctor.map φ.snd) ≫ ((eAt b).app y.snd).hom :=
          congrArg (· ≫ ((eAt b).app y.snd).hom) φ.w
        _ = x.iso.hom ≫ ((t.app ⟨b⟩).toFunctor.map φ.snd ≫ ((eAt b).app y.snd).hom) :=
          Category.assoc _ _ _
        _ = x.iso.hom ≫ (((eAt b).app x.snd).hom ≫ (t'.app ⟨b⟩).toFunctor.map φ.snd) :=
          congrArg (x.iso.hom ≫ ·) (((eAt b).hom.naturality φ.snd))
        _ = (x.iso.hom ≫ ((eAt b).app x.snd).hom) ≫ (t'.app ⟨b⟩).toFunctor.map φ.snd :=
          (Category.assoc _ _ _).symm⟩
    map_id := by intro x; apply Limits.CategoricalPullback.hom_ext <;> rfl
    map_comp := by intro x y z φ ψ; apply Limits.CategoricalPullback.hom_ext <;> rfl
  }
  let fromTarget (b : Scheme.{u}ᵒᵖ) :
      Limits.CategoricalPullback (q.app ⟨b⟩).toFunctor (t'.app ⟨b⟩).toFunctor ⥤
        Limits.CategoricalPullback (q.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor := {
    obj := fun x => ⟨x.fst, x.snd, x.iso ≪≫ (eAt b).symm.app x.snd⟩
    map := fun {x y} φ => ⟨φ.fst, φ.snd, by
      simp only [Iso.trans_hom]
      calc (q.app ⟨b⟩).toFunctor.map φ.fst ≫ (y.iso.hom ≫ ((eAt b).symm.app y.snd).hom) =
            ((q.app ⟨b⟩).toFunctor.map φ.fst ≫ y.iso.hom) ≫ ((eAt b).symm.app y.snd).hom :=
          (Category.assoc _ _ _).symm
        _ = (x.iso.hom ≫ (t'.app ⟨b⟩).toFunctor.map φ.snd) ≫ ((eAt b).symm.app y.snd).hom :=
          congrArg (· ≫ ((eAt b).symm.app y.snd).hom) φ.w
        _ = x.iso.hom ≫ ((t'.app ⟨b⟩).toFunctor.map φ.snd ≫ ((eAt b).symm.app y.snd).hom) :=
          Category.assoc _ _ _
        _ = x.iso.hom ≫ (((eAt b).symm.app x.snd).hom ≫ (t.app ⟨b⟩).toFunctor.map φ.snd) :=
          congrArg (x.iso.hom ≫ ·) (((eAt b).symm.hom.naturality φ.snd))
        _ = (x.iso.hom ≫ ((eAt b).symm.app x.snd).hom) ≫ (t.app ⟨b⟩).toFunctor.map φ.snd :=
          (Category.assoc _ _ _).symm⟩
    map_id := by intro x; apply Limits.CategoricalPullback.hom_ext <;> rfl
    map_comp := by intro x y z φ ψ; apply Limits.CategoricalPullback.hom_ext <;> rfl
  }
  have hEquiv (b : Scheme.{u}ᵒᵖ) : (toTarget b).IsEquivalence := by
    have hhom (x : Limits.CategoricalPullback (q.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor) :
        ((eAt b).app x.snd).hom ≫ ((eAt b).symm.app x.snd).hom = 𝟙 _ := by
      simpa [eAt] using
        Cat.Hom.hom_inv_id_toNatTrans_app (Pseudofunctor.StrongTrans.isoApp eIso ⟨b⟩) x.snd
    have hinv (x : Limits.CategoricalPullback (q.app ⟨b⟩).toFunctor (t'.app ⟨b⟩).toFunctor) :
        ((eAt b).symm.app x.snd).hom ≫ ((eAt b).app x.snd).hom = 𝟙 _ := by
      simpa [eAt] using
        Cat.Hom.inv_hom_id_toNatTrans_app (Pseudofunctor.StrongTrans.isoApp eIso ⟨b⟩) x.snd
    refine Functor.IsEquivalence.mk' (fromTarget b) ?_ ?_
    · refine NatIso.ofComponents (fun x => Limits.CategoricalPullback.mkIso
        (Iso.refl _) (Iso.refl _) ?_) ?_
      · simp [toTarget, fromTarget, Category.assoc, hhom, hinv]
      · intro x y φ
        apply Limits.CategoricalPullback.hom_ext <;> simp [toTarget, fromTarget]
    · refine NatIso.ofComponents (fun x => Limits.CategoricalPullback.mkIso
        (Iso.refl _) (Iso.refl _) ?_) ?_
      · simp [toTarget, fromTarget, Category.assoc, hhom, hinv]
      · intro x y φ
        apply Limits.CategoricalPullback.hom_ext <;> simp [toTarget, fromTarget]
  have hNat : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q t u ⋙ toTarget b') ≅
        (toTarget b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q t' u) := by
    intro b b' u
    refine NatIso.ofComponents (fun x => ?_) ?_
    · have hmod := congrArg (fun η => η.toNatTrans.app x.snd) (eIso.inv.as.naturality u.toLoc)
      dsimp at hmod
      have hmod' :
          (eAt b').inv.app (((schemeStack T).toSchPseudofunctor.map
              u.toLoc).toFunctor.obj x.snd) ≫
            (t.naturality u.toLoc).hom.toNatTrans.app x.snd =
          (t'.naturality u.toLoc).hom.toNatTrans.app x.snd ≫
            (G.map u.toLoc).toFunctor.map ((eAt b).inv.app x.snd) := by
        simpa only [eAt, Cat.Hom.toNatIso_inv,
          Pseudofunctor.StrongTrans.isoApp_inv] using hmod
      refine Limits.CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_
      simp only [Functor.comp_obj, toTarget, Iso.refl_hom, Iso.trans_hom,
        TauCeti.Stack.twoFiberProduct.map_obj_fst, TauCeti.Stack.twoFiberProduct.map_obj_snd]
      have hLeftId := congrArg
        (fun r => r ≫ ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q t' u).obj
          ((toTarget b).obj x)).iso.hom)
        ((q.app ⟨b'⟩).toFunctor.map_id ((F.map u.toLoc).toFunctor.obj x.fst))
      have hRightId := congrArg
        (fun r => (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q t u).obj x).iso.hom ≫
            ((eAt b').app (((schemeStack T).toSchPseudofunctor.map
              u.toLoc).toFunctor.obj x.snd)).hom) ≫ r)
        ((t'.app ⟨b'⟩).toFunctor.map_id
          (((schemeStack T).toSchPseudofunctor.map
            u.toLoc).toFunctor.obj x.snd))
      refine hLeftId.trans ((Category.id_comp _).trans
        (Eq.trans ?_ ((Category.comp_id _).symm.trans hRightId.symm)))
      have hmap_t0 : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q t' u).obj
            ((toTarget b).obj x)).iso.hom =
          (q.naturality u.toLoc).hom.toNatTrans.app x.fst ≫
            (G.map u.toLoc).toFunctor.map ((toTarget b).obj x).iso.hom ≫
              (t'.naturality u.toLoc).inv.toNatTrans.app x.snd :=
        HodgeAtoms.Stack.twoFibreProduct_map_obj_iso_hom
          (f := q) (g := t') u ((toTarget b).obj x)
      have hmap_t1 : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q t u).obj x).iso.hom =
          (q.naturality u.toLoc).hom.toNatTrans.app x.fst ≫
            (G.map u.toLoc).toFunctor.map x.iso.hom ≫
              (t.naturality u.toLoc).inv.toNatTrans.app x.snd :=
        HodgeAtoms.Stack.twoFibreProduct_map_obj_iso_hom
          (f := q) (g := t) u x
      rw [hmap_t0, hmap_t1]
      simp only [toTarget, Iso.trans_hom, Iso.app_hom, Iso.symm_hom,
        Functor.map_comp, Category.assoc]
      have hmod'' : (eAt b').inv.app (((schemeStack T).toSchPseudofunctor.map
            u.toLoc).toFunctor.obj x.snd) =
          (t'.naturality u.toLoc).hom.toNatTrans.app x.snd ≫
            (G.map u.toLoc).toFunctor.map ((eAt b).inv.app x.snd) ≫
            (t.naturality u.toLoc).inv.toNatTrans.app x.snd := by
        calc (eAt b').inv.app (((schemeStack T).toSchPseudofunctor.map
              u.toLoc).toFunctor.obj x.snd)
            = ((eAt b').inv.app (((schemeStack T).toSchPseudofunctor.map
                u.toLoc).toFunctor.obj x.snd) ≫
                (t.naturality u.toLoc).hom.toNatTrans.app x.snd) ≫
                (t.naturality u.toLoc).inv.toNatTrans.app x.snd := by
              simp [Category.assoc]
          _ = ((t'.naturality u.toLoc).hom.toNatTrans.app x.snd ≫
                (G.map u.toLoc).toFunctor.map ((eAt b).inv.app x.snd)) ≫
                (t.naturality u.toLoc).inv.toNatTrans.app x.snd := by
              rw [hmod']
          _ = (t'.naturality u.toLoc).hom.toNatTrans.app x.snd ≫
                (G.map u.toLoc).toFunctor.map ((eAt b).inv.app x.snd) ≫
                (t.naturality u.toLoc).inv.toNatTrans.app x.snd :=
              Category.assoc _ _ _
      have key : (G.map u.toLoc).toFunctor.map ((eAt b).hom.app x.snd) ≫
            (t'.naturality u.toLoc).inv.toNatTrans.app x.snd =
          (t.naturality u.toLoc).inv.toNatTrans.app x.snd ≫
            ((eAt b').hom.app (((schemeStack T).toSchPseudofunctor.map
              u.toLoc).toFunctor.obj x.snd)) := by
        calc (G.map u.toLoc).toFunctor.map ((eAt b).hom.app x.snd) ≫
              (t'.naturality u.toLoc).inv.toNatTrans.app x.snd
            = (t.naturality u.toLoc).inv.toNatTrans.app x.snd ≫
                (t.naturality u.toLoc).hom.toNatTrans.app x.snd ≫
                (G.map u.toLoc).toFunctor.map ((eAt b).hom.app x.snd) ≫
                (t'.naturality u.toLoc).inv.toNatTrans.app x.snd := by
              simp [Category.assoc, Cat.Hom.inv_hom_id_toNatTrans_app]
          _ = (t.naturality u.toLoc).inv.toNatTrans.app x.snd ≫
                ((eAt b').hom.app (((schemeStack T).toSchPseudofunctor.map
                  u.toLoc).toFunctor.obj x.snd)) := by
              congr 1
              apply (cancel_epi ((eAt b').inv.app
                (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj x.snd))).mp
              simp only [← Category.assoc, hmod', ← Functor.map_comp, Iso.inv_hom_id_app,
                Functor.map_id, Cat.Hom.hom_inv_id_toNatTrans_app, Category.id_comp,
                Category.comp_id]
              rw [Category.assoc ((t'.naturality u.toLoc).hom.toNatTrans.app x.snd)
                ((G.map u.toLoc).toFunctor.map ((eAt b).inv.app x.snd))
                ((G.map u.toLoc).toFunctor.map ((eAt b).hom.app x.snd)),
                ← Functor.map_comp, Iso.inv_hom_id_app]
              simp [Category.assoc]
      rw [key]
      repeat rw [← Category.assoc]
      rfl
    · intro X Y f
      apply Limits.CategoricalPullback.hom_ext <;> exact (Category.comp_id _).trans (Category.id_comp _).symm
  let R' : SpaceRep q t' := {
    space := R.space
    isAlgebraicSpace := R.isAlgebraicSpace
    equiv := fun b => R.equiv b ⋙ toTarget b
    isEquivalence := fun b =>
      @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ (R.isEquivalence b) (hEquiv b)
    naturality := fun {b b'} u =>
      (CategoryTheory.Functor.associator _ _ _).symm ≪≫
        CategoryTheory.Functor.isoWhiskerRight (R.naturality u) _ ≪≫
        CategoryTheory.Functor.associator _ _ _ ≪≫
        CategoryTheory.Functor.isoWhiskerLeft (R.equiv b) (hNat u) ≪≫
        (CategoryTheory.Functor.associator _ _ _).symm
  }
  have htoBase : R'.toBase = R.toBase := by
    ext b x
    rfl
  exact ⟨R', Iso.refl R.space, by simp only [Iso.refl_hom, htoBase]; exact Category.id_comp _⟩

end HodgeAtoms.Stack
