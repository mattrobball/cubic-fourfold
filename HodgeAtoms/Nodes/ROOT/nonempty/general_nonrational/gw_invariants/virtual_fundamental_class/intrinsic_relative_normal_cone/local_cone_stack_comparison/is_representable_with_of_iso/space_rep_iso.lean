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

/-- A representation of the 2-fibre product along a strong transformation is transported across
an isomorphism of strong transformations without changing its projection to the test scheme. -/
@[blueprint "HodgeAtoms.Stack.SpaceRep.iso_congr"]
theorem SpaceRep.iso_congr {P : BaseHomProperty.{u}} {F G : SchPseudofunctor.{u}}
    {f g : F ⟶ G}
    {T : Scheme.{u}}
    {t : (schemeStack T).toSchPseudofunctor.StrongTrans G}
    (e : f ≅ g) (R : SpaceRep f t) (hP : P R.toBase) :
    ∃ R' : SpaceRep g t, P R'.toBase := by
  let eAt (b : Scheme.{u}ᵒᵖ) :
      (f.app ⟨b⟩).toFunctor ≅ (g.app ⟨b⟩).toFunctor :=
    Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨b⟩)
  let toTarget (b : Scheme.{u}ᵒᵖ) :
      CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ⥤
        CategoricalPullback (g.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor := {
    obj := fun x => ⟨x.fst, x.snd, (eAt b).symm.app x.fst ≪≫ x.iso⟩
    map := fun {x y} φ => ⟨φ.fst, φ.snd, by
      simp only [Iso.trans_hom]
      calc
        ((g.app ⟨b⟩).toFunctor).map φ.fst ≫ ((eAt b).symm.app y.fst).hom ≫ y.iso.hom =
            ((eAt b).symm.app x.fst).hom ≫ ((f.app ⟨b⟩).toFunctor).map φ.fst ≫ y.iso.hom := by
              simpa [Category.assoc, Iso.app_hom] using
                congrArg (fun q => q ≫ y.iso.hom)
                  ((eAt b).symm.hom.naturality φ.fst)
        _ = (((eAt b).symm.app x.fst).hom ≫ x.iso.hom) ≫
              ((t.app ⟨b⟩).toFunctor).map φ.snd := by
              calc
                _ = ((eAt b).symm.app x.fst).hom ≫
                    (((f.app ⟨b⟩).toFunctor).map φ.fst ≫ y.iso.hom) :=
                      rfl
                _ = ((eAt b).symm.app x.fst).hom ≫
                    (x.iso.hom ≫ ((t.app ⟨b⟩).toFunctor).map φ.snd) :=
                      congrArg (fun q => ((eAt b).symm.app x.fst).hom ≫ q) φ.w
                _ = _ := (Category.assoc ((eAt b).symm.app x.fst).hom x.iso.hom
                  ((t.app ⟨b⟩).toFunctor.map φ.snd)).symm
    ⟩
    map_id := by intro x; apply CategoricalPullback.hom_ext <;> rfl
    map_comp := by intro x y z φ ψ; apply CategoricalPullback.hom_ext <;> rfl
  }
  let fromTarget (b : Scheme.{u}ᵒᵖ) :
      CategoricalPullback (g.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ⥤
        CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor := {
    obj := fun x => ⟨x.fst, x.snd, (eAt b).app x.fst ≪≫ x.iso⟩
    map := fun {x y} φ => ⟨φ.fst, φ.snd, by
      simp only [Iso.trans_hom]
      calc
        ((f.app ⟨b⟩).toFunctor).map φ.fst ≫ ((eAt b).app y.fst).hom ≫ y.iso.hom =
            ((eAt b).app x.fst).hom ≫ ((g.app ⟨b⟩).toFunctor).map φ.fst ≫ y.iso.hom := by
              simpa [Category.assoc, Iso.app_hom] using
                congrArg (fun q => q ≫ y.iso.hom) ((eAt b).hom.naturality φ.fst)
        _ = (((eAt b).app x.fst).hom ≫ x.iso.hom) ≫
              ((t.app ⟨b⟩).toFunctor).map φ.snd := by
              calc
                _ = ((eAt b).app x.fst).hom ≫
                    (((g.app ⟨b⟩).toFunctor).map φ.fst ≫ y.iso.hom) :=
                      rfl
                _ = ((eAt b).app x.fst).hom ≫
                    (x.iso.hom ≫ ((t.app ⟨b⟩).toFunctor).map φ.snd) :=
                      congrArg (fun q => ((eAt b).app x.fst).hom ≫ q) φ.w
                _ = _ := (Category.assoc ((eAt b).app x.fst).hom x.iso.hom
                  ((t.app ⟨b⟩).toFunctor.map φ.snd)).symm
    ⟩
    map_id := by intro x; apply CategoricalPullback.hom_ext <;> rfl
    map_comp := by intro x y z φ ψ; apply CategoricalPullback.hom_ext <;> rfl
  }
  have hEquiv (b : Scheme.{u}ᵒᵖ) : (toTarget b).IsEquivalence := by
    have hhom (x : (f.app ⟨b⟩).toFunctor ⊡ (t.app ⟨b⟩).toFunctor) :
        ((eAt b).app x.fst).hom ≫ ((eAt b).symm.app x.fst).hom = 𝟙 _ := by
      simpa [eAt] using
        Cat.Hom.hom_inv_id_toNatTrans_app (Pseudofunctor.StrongTrans.isoApp e ⟨b⟩) x.fst
    have hinv (x : (g.app ⟨b⟩).toFunctor ⊡ (t.app ⟨b⟩).toFunctor) :
        ((eAt b).symm.app x.fst).hom ≫ ((eAt b).app x.fst).hom = 𝟙 _ := by
      simpa [eAt] using
        Cat.Hom.inv_hom_id_toNatTrans_app (Pseudofunctor.StrongTrans.isoApp e ⟨b⟩) x.fst
    refine Functor.IsEquivalence.mk' (fromTarget b) ?_ ?_
    · refine NatIso.ofComponents (fun x => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_) ?_
      · simp [toTarget, fromTarget, Category.assoc, hhom]
      · intro x y φ
        apply CategoricalPullback.hom_ext <;> simp [toTarget, fromTarget]
    · refine NatIso.ofComponents (fun x => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_) ?_
      · simp [toTarget, fromTarget, Category.assoc, hinv]
      · intro x y φ
        apply CategoricalPullback.hom_ext <;> simp [toTarget, fromTarget]
  have hNat : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
      TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t u ⋙ toTarget b' ≅
        toTarget b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t u := by
    intro b b' u
    refine NatIso.ofComponents (fun x => ?_) ?_
    · have hmod := congrArg (fun η => η.toNatTrans.app x.fst) (e.inv.as.naturality u.toLoc)
      dsimp at hmod
      have hmod' :
          (eAt b').inv.app ((F.map u.toLoc).toFunctor.obj x.fst) ≫
              (f.naturality u.toLoc).hom.toNatTrans.app x.fst =
            (g.naturality u.toLoc).hom.toNatTrans.app x.fst ≫
              (G.map u.toLoc).toFunctor.map ((eAt b).inv.app x.fst) := by
        simpa only [eAt, Cat.Hom.toNatIso_inv,
          Pseudofunctor.StrongTrans.isoApp_inv] using hmod
      refine CategoricalPullback.mkIso
        (Iso.refl ((F.map u.toLoc).toFunctor.obj x.fst))
        (Iso.refl (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj x.snd)) ?_
      change
        (g.app ⟨b'⟩).toFunctor.map (𝟙 ((F.map u.toLoc).toFunctor.obj x.fst)) ≫
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t u).obj ((toTarget b).obj x)).iso.hom =
          ((eAt b').inv.app ((F.map u.toLoc).toFunctor.obj x.fst) ≫
              ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t u).obj x).iso.hom) ≫
            (t.app ⟨b'⟩).toFunctor.map
              (𝟙 (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj x.snd))
      have hLeftId := congrArg
        (fun q => q ≫ ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t u).obj ((toTarget b).obj x)).iso.hom)
        ((g.app ⟨b'⟩).toFunctor.map_id ((F.map u.toLoc).toFunctor.obj x.fst))
      have hRightId := congrArg
        (fun q => ((eAt b').inv.app ((F.map u.toLoc).toFunctor.obj x.fst) ≫
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t u).obj x).iso.hom) ≫ q)
        ((t.app ⟨b'⟩).toFunctor.map_id
          (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj x.snd))
      refine hLeftId.trans ((Category.id_comp _).trans
        (Eq.trans ?_ ((Category.comp_id _).symm.trans hRightId.symm)))
      have hmap_g : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t u).obj ((toTarget b).obj x)).iso.hom =
          (g.naturality u.toLoc).hom.toNatTrans.app x.fst ≫
            (G.map u.toLoc).toFunctor.map ((toTarget b).obj x).iso.hom ≫
              (t.naturality u.toLoc).inv.toNatTrans.app x.snd :=
        HodgeAtoms.Stack.twoFibreProduct_map_obj_iso_hom
          (f := g) (g := t) u ((toTarget b).obj x)
      have hmap_f : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t u).obj x).iso.hom =
          (f.naturality u.toLoc).hom.toNatTrans.app x.fst ≫
            (G.map u.toLoc).toFunctor.map x.iso.hom ≫
              (t.naturality u.toLoc).inv.toNatTrans.app x.snd :=
        HodgeAtoms.Stack.twoFibreProduct_map_obj_iso_hom (f := f) (g := t) u x
      rw [hmap_g, hmap_f]
      simp only [toTarget, Iso.trans_hom, Iso.app_hom, Iso.symm_hom,
        Functor.map_comp, Category.assoc]
      have hmodComp := congrArg (fun q => q ≫ ((G.map u.toLoc).toFunctor.map x.iso.hom ≫
        (t.naturality u.toLoc).inv.toNatTrans.app x.snd)) hmod'.symm
      simp only [Category.assoc] at hmodComp
      exact hmodComp
    · intro x y φ
      apply CategoricalPullback.hom_ext <;>
        exact (Category.comp_id _).trans (Category.id_comp _).symm
  let R' : SpaceRep g t := {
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
