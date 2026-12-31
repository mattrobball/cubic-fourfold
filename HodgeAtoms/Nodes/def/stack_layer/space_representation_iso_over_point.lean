module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.NatIso
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import HodgeAtoms.Nodes.«def».stack_layer.base_hom_property
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Limits CategoricalPullback
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- A representation of the 2-fibre product along a strong transformation is transported across
an isomorphism of the point maps without changing its projection to the test scheme. -/
@[blueprint "def.stack_layer.space_representation_iso_over_point"]
theorem SpaceRep.iso_congr_point {P : BaseHomProperty.{u}} {F G : SchPseudofunctor.{u}}
    {f : F.StrongTrans G}
    {T : Scheme.{u}}
    {t t' : (schemeStack T).toSchPseudofunctor ⟶ G}
    (e : t ≅ t') (R : SpaceRep f t) (hP : P R.toBase) :
    ∃ R' : SpaceRep f t', P R'.toBase := by
  let eAt (b : Scheme.{u}ᵒᵖ) :
      (t.app ⟨b⟩).toFunctor ≅ (t'.app ⟨b⟩).toFunctor :=
    Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨b⟩)
  let toTarget (b : Scheme.{u}ᵒᵖ) :
      CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ⥤
        CategoricalPullback (f.app ⟨b⟩).toFunctor (t'.app ⟨b⟩).toFunctor := {
    obj := fun x => ⟨x.fst, x.snd, x.iso ≪≫ (eAt b).app x.snd⟩
    map := fun {x y} φ => ⟨φ.fst, φ.snd, by
      simp only [Iso.trans_hom]
      calc
        ((f.app ⟨b⟩).toFunctor).map φ.fst ≫ (y.iso.hom ≫ ((eAt b).app y.snd).hom) =
            ((f.app ⟨b⟩).toFunctor.map φ.fst ≫ y.iso.hom) ≫ ((eAt b).app y.snd).hom :=
          (Category.assoc _ _ _).symm
        _ = (x.iso.hom ≫ ((t.app ⟨b⟩).toFunctor).map φ.snd) ≫ ((eAt b).app y.snd).hom := by
          congr 1
          exact φ.w
        _ = x.iso.hom ≫ (((t.app ⟨b⟩).toFunctor).map φ.snd ≫ ((eAt b).app y.snd).hom) :=
          Category.assoc _ _ _
        _ = x.iso.hom ≫ (((eAt b).app x.snd).hom ≫ (t'.app ⟨b⟩).toFunctor.map φ.snd) := by
          congr 1
          exact (eAt b).hom.naturality φ.snd
        _ = (x.iso.hom ≫ ((eAt b).app x.snd).hom) ≫ (t'.app ⟨b⟩).toFunctor.map φ.snd :=
          (Category.assoc _ _ _).symm
    ⟩
    map_id := by intro x; apply CategoricalPullback.hom_ext <;> rfl
    map_comp := by intro x y z φ ψ; apply CategoricalPullback.hom_ext <;> rfl
  }
  let fromTarget (b : Scheme.{u}ᵒᵖ) :
      CategoricalPullback (f.app ⟨b⟩).toFunctor (t'.app ⟨b⟩).toFunctor ⥤
        CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor := {
    obj := fun x => ⟨x.fst, x.snd, x.iso ≪≫ (eAt b).symm.app x.snd⟩
    map := fun {x y} φ => ⟨φ.fst, φ.snd, by
      simp only [Iso.trans_hom]
      calc
        ((f.app ⟨b⟩).toFunctor).map φ.fst ≫ (y.iso.hom ≫ ((eAt b).symm.app y.snd).hom) =
            ((f.app ⟨b⟩).toFunctor.map φ.fst ≫ y.iso.hom) ≫ ((eAt b).symm.app y.snd).hom :=
          (Category.assoc _ _ _).symm
        _ = (x.iso.hom ≫ ((t'.app ⟨b⟩).toFunctor).map φ.snd) ≫ ((eAt b).symm.app y.snd).hom := by
          congr 1
          exact φ.w
        _ = x.iso.hom ≫ (((t'.app ⟨b⟩).toFunctor).map φ.snd ≫ ((eAt b).symm.app y.snd).hom) :=
          Category.assoc _ _ _
        _ = x.iso.hom ≫ (((eAt b).symm.app x.snd).hom ≫ (t.app ⟨b⟩).toFunctor.map φ.snd) := by
          congr 1
          exact (eAt b).inv.naturality φ.snd
        _ = (x.iso.hom ≫ ((eAt b).symm.app x.snd).hom) ≫ (t.app ⟨b⟩).toFunctor.map φ.snd :=
          (Category.assoc _ _ _).symm
    ⟩
    map_id := by intro x; apply CategoricalPullback.hom_ext <;> rfl
    map_comp := by intro x y z φ ψ; apply CategoricalPullback.hom_ext <;> rfl
  }
  have hEquiv (b : Scheme.{u}ᵒᵖ) : (toTarget b).IsEquivalence := by
    have hhom (x : (f.app ⟨b⟩).toFunctor ⊡ (t.app ⟨b⟩).toFunctor) :
        ((eAt b).app x.snd).hom ≫ ((eAt b).symm.app x.snd).hom = 𝟙 _ := by
      simpa [eAt] using
        Cat.Hom.hom_inv_id_toNatTrans_app (Pseudofunctor.StrongTrans.isoApp e ⟨b⟩) x.snd
    have hinv (x : (f.app ⟨b⟩).toFunctor ⊡ (t'.app ⟨b⟩).toFunctor) :
        ((eAt b).symm.app x.snd).hom ≫ ((eAt b).app x.snd).hom = 𝟙 _ := by
      simpa [eAt] using
        Cat.Hom.inv_hom_id_toNatTrans_app (Pseudofunctor.StrongTrans.isoApp e ⟨b⟩) x.snd
    refine Functor.IsEquivalence.mk' (fromTarget b) ?_ ?_
    · refine NatIso.ofComponents (fun x => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_) ?_
      · simp [toTarget, fromTarget]
      · intro x y φ
        apply CategoricalPullback.hom_ext <;> simp [toTarget, fromTarget]
    · refine NatIso.ofComponents (fun x => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_) ?_
      · simp [toTarget, fromTarget]
      · intro x y φ
        apply CategoricalPullback.hom_ext <;> simp [toTarget, fromTarget]
  have hNat : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
      TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t u ⋙ toTarget b' ≅
        toTarget b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t' u := by
    intro b b' u
    refine NatIso.ofComponents (fun x => ?_) ?_
    · have hmod := congrArg (fun η => η.toNatTrans.app x.snd) (e.hom.as.naturality u.toLoc)
      dsimp at hmod
      have hmod' :
          ((eAt b').app (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj x.snd)).hom ≫
              (t'.naturality u.toLoc).hom.toNatTrans.app x.snd =
            (t.naturality u.toLoc).hom.toNatTrans.app x.snd ≫
              ((G.map u.toLoc).toFunctor).map (((eAt b).app x.snd).hom) := by
        simpa [eAt] using hmod
      refine CategoricalPullback.mkIso
        (Iso.refl ((F.map u.toLoc).toFunctor.obj x.fst))
        (Iso.refl (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj x.snd)) ?_
      change
        (f.app ⟨b'⟩).toFunctor.map
            (𝟙 ((F.map u.toLoc).toFunctor.obj x.fst)) ≫
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t' u).obj
              ((toTarget b).obj x)).iso.hom =
          (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t u).obj x).iso.hom ≫
            ((eAt b').app
              (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj x.snd)).hom) ≫
            (t'.app ⟨b'⟩).toFunctor.map
              (𝟙 (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj x.snd))
      have hLeftId := congrArg
        (fun q => q ≫ ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t' u).obj
          ((toTarget b).obj x)).iso.hom)
        ((f.app ⟨b'⟩).toFunctor.map_id ((F.map u.toLoc).toFunctor.obj x.fst))
      have hRightId := congrArg
        (fun q => (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t u).obj x).iso.hom ≫
          ((eAt b').app
            (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj x.snd)).hom) ≫ q)
        ((t'.app ⟨b'⟩).toFunctor.map_id
          (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj x.snd))
      refine hLeftId.trans ((Category.id_comp _).trans
        (Eq.trans ?_ ((Category.comp_id _).symm.trans hRightId.symm)))
      have hmap_g : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t' u).obj
          ((toTarget b).obj x)).iso.hom =
          (f.naturality u.toLoc).hom.toNatTrans.app x.fst ≫
            (G.map u.toLoc).toFunctor.map ((toTarget b).obj x).iso.hom ≫
              (t'.naturality u.toLoc).inv.toNatTrans.app x.snd :=
        HodgeAtoms.Stack.twoFibreProduct_map_obj_iso_hom (f := f) (g := t') u ((toTarget b).obj x)
      have hmap_f : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t u).obj x).iso.hom =
          (f.naturality u.toLoc).hom.toNatTrans.app x.fst ≫
            (G.map u.toLoc).toFunctor.map x.iso.hom ≫
              (t.naturality u.toLoc).inv.toNatTrans.app x.snd :=
        HodgeAtoms.Stack.twoFibreProduct_map_obj_iso_hom (f := f) (g := t) u x
      rw [hmap_g]
      simp only [toTarget, Iso.trans_hom, Functor.map_comp]
      rw [hmap_f]
      have hstar : (G.map u.toLoc).toFunctor.map (((eAt b).app x.snd).hom) ≫
          (t'.naturality u.toLoc).inv.toNatTrans.app x.snd =
        (t.naturality u.toLoc).inv.toNatTrans.app x.snd ≫
          ((eAt b').app (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj x.snd)).hom := by
        have h1 : (t.naturality u.toLoc).inv.toNatTrans.app x.snd ≫
            (t.naturality u.toLoc).hom.toNatTrans.app x.snd = 𝟙 _ :=
          Cat.Hom.inv_hom_id_toNatTrans_app _ _
        have h1' : (t.naturality u.toLoc).hom.toNatTrans.app x.snd ≫
            (t.naturality u.toLoc).inv.toNatTrans.app x.snd = 𝟙 _ :=
          Cat.Hom.hom_inv_id_toNatTrans_app _ _
        have h2 : (t'.naturality u.toLoc).hom.toNatTrans.app x.snd ≫
            (t'.naturality u.toLoc).inv.toNatTrans.app x.snd = 𝟙 _ :=
          Cat.Hom.hom_inv_id_toNatTrans_app _ _
        apply (cancel_epi ((t.naturality u.toLoc).hom.toNatTrans.app x.snd)).mp
        calc
          (t.naturality u.toLoc).hom.toNatTrans.app x.snd ≫
                ((G.map u.toLoc).toFunctor.map ((eAt b).app x.snd).hom ≫
                  (t'.naturality u.toLoc).inv.toNatTrans.app x.snd)
              = ((t.naturality u.toLoc).hom.toNatTrans.app x.snd ≫
                    (G.map u.toLoc).toFunctor.map ((eAt b).app x.snd).hom) ≫
                  (t'.naturality u.toLoc).inv.toNatTrans.app x.snd :=
            (Category.assoc _ _ _).symm
          _ = (((eAt b').app (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj x.snd)).hom ≫
                    (t'.naturality u.toLoc).hom.toNatTrans.app x.snd) ≫
                  (t'.naturality u.toLoc).inv.toNatTrans.app x.snd := by rw [hmod']
          _ = ((eAt b').app (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj x.snd)).hom ≫
                  ((t'.naturality u.toLoc).hom.toNatTrans.app x.snd ≫
                    (t'.naturality u.toLoc).inv.toNatTrans.app x.snd) := Category.assoc _ _ _
          _ = ((eAt b').app (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj x.snd)).hom := by
            rw [h2]
            exact Category.comp_id _
          _ = (t.naturality u.toLoc).hom.toNatTrans.app x.snd ≫
                  ((t.naturality u.toLoc).inv.toNatTrans.app x.snd ≫
                    ((eAt b').app (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj x.snd)).hom) := by
            rw [← Category.assoc, h1']
            exact (Category.id_comp _).symm
      calc (f.naturality u.toLoc).hom.toNatTrans.app x.fst ≫
            ((G.map u.toLoc).toFunctor.map x.iso.hom ≫
                (G.map u.toLoc).toFunctor.map ((eAt b).app x.snd).hom) ≫
              (t'.naturality u.toLoc).inv.toNatTrans.app x.snd
          = (f.naturality u.toLoc).hom.toNatTrans.app x.fst ≫
              (G.map u.toLoc).toFunctor.map x.iso.hom ≫
                ((G.map u.toLoc).toFunctor.map ((eAt b).app x.snd).hom ≫
                  (t'.naturality u.toLoc).inv.toNatTrans.app x.snd) := by
            rw [Category.assoc]
        _ = (f.naturality u.toLoc).hom.toNatTrans.app x.fst ≫
              (G.map u.toLoc).toFunctor.map x.iso.hom ≫
                ((t.naturality u.toLoc).inv.toNatTrans.app x.snd ≫
                  ((eAt b').app (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj x.snd)).hom) := by
            rw [hstar]
        _ = ((f.naturality u.toLoc).hom.toNatTrans.app x.fst ≫
                (G.map u.toLoc).toFunctor.map x.iso.hom ≫
                  (t.naturality u.toLoc).inv.toNatTrans.app x.snd) ≫
              ((eAt b').app (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj x.snd)).hom := by
            symm
            rw [Category.assoc, Category.assoc]
    · intro x y φ
      apply CategoricalPullback.hom_ext <;>
        exact (Category.comp_id _).trans (Category.id_comp _).symm
  let R' : SpaceRep f t' := {
    space := R.space
    isAlgebraicSpace := R.isAlgebraicSpace
    equiv := fun b => R.equiv b ⋙ toTarget b
    isEquivalence := fun b =>
      @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ (R.isEquivalence b) (hEquiv b)
    naturality := fun {b b'} u =>
      (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (R.naturality u) _ ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (R.equiv b) (hNat u) ≪≫
        (Functor.associator _ _ _).symm
  }
  have hbase : R'.toBase = R.toBase := by rfl
  exact ⟨R', by rw [hbase]; exact hP⟩

end HodgeAtoms.Stack
