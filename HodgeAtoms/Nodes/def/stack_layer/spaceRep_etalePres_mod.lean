module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans WithZero

namespace HodgeAtoms.Stack

universe u v w

attribute [local instance] CategoryTheory.uliftCategory

@[blueprint "spaceRep_etalePres_mod"]
theorem spaceRep_etalePres_mod {Z_st : StackInGroupoids.{u}} {T₁ T₂ : Scheme.{u}}
    (tS₂ : StackInGroupoids.Hom (schemeStack T₂) Z_st)
    (tS₁ : StackInGroupoids.Hom (schemeStack T₁) Z_st)
    (R : SpaceRep tS₂ tS₁) {Z : Scheme.{u}} (q : yoneda.obj Z ⟶ R.space) :
    let z₁ : Z ⟶ T₁ := yoneda.preimage (q ≫ R.toBase)
    let z₂ : Z ⟶ T₂ := yoneda.preimage (q ≫ R.toSource)
    let mz₁ : StackInGroupoids.Hom (schemeStack Z) (schemeStack T₁) :=
      HodgeAtoms.Stack.ofPresheafHom (yoneda.map z₁)
    let mz₂ : StackInGroupoids.Hom (schemeStack Z) (schemeStack T₂) :=
      HodgeAtoms.Stack.ofPresheafHom (yoneda.map z₂)
    Nonempty (Pseudofunctor.StrongTrans.Modification
      (mz₂.vcomp tS₂) (mz₁.vcomp tS₁)) := by
  intro z₁ z₂ mz₁ mz₂
  have hfst : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ) (f : (schemeStack Z).toSchPseudofunctor.obj b),
      pt (yoneda.obj T₂) (R.objOf (q.app b.as (pt (yoneda.obj Z) f))).fst =
        pt (yoneda.obj Z) f ≫ z₂ := by
    intro b f
    change (q ≫ R.toSource).app b.as (pt (yoneda.obj Z) f) =
      (yoneda.map z₂).app b.as (pt (yoneda.obj Z) f)
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (yoneda.map_preimage (q ≫ R.toSource)).symm b.as) _
  have hsnd : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ) (f : (schemeStack Z).toSchPseudofunctor.obj b),
      pt (yoneda.obj T₁) (R.objOf (q.app b.as (pt (yoneda.obj Z) f))).snd =
        pt (yoneda.obj Z) f ≫ z₁ := by
    intro b f
    change (q ≫ R.toBase).app b.as (pt (yoneda.obj Z) f) =
      (yoneda.map z₁).app b.as (pt (yoneda.obj Z) f)
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (yoneda.map_preimage (q ≫ R.toBase)).symm b.as) _
  refine ⟨{
    app := fun b =>
      ({ app := fun f =>
          let cf := R.objOf (q.app b.as (pt (yoneda.obj Z) f))
          (tS₂.app b).toFunctor.map (homOfEq (yoneda.obj T₂) (hfst b f).symm) ≫
            cf.iso.hom ≫ (tS₁.app b).toFunctor.map (homOfEq (yoneda.obj T₁) (hsnd b f))
         naturality := fun {f₁ f₂} m => by
           obtain rfl : f₁ = f₂ := pt_injective (hom_eq (yoneda.obj Z) m)
           have : m = 𝟙 _ := Discrete.hom_eq
           subst this; simp } :
        ((mz₂.vcomp tS₂).app b).toFunctor ⟶ ((mz₁.vcomp tS₁).app b).toFunctor).toCatHom₂
    naturality := fun {a b} v => by
      ext f
      let f' := ((schemeStack Z).toSchPseudofunctor.map v).toFunctor.obj f
      let x := q.app a.as (pt (yoneda.obj Z) f)
      let x' := q.app b.as (pt (yoneda.obj Z) f')
      have hx' : x' = R.space.map v.as x := NatTrans.naturality_apply q v.as (pt (yoneda.obj Z) f)
      let ic : R.objOf x' ≅ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} tS₂ tS₁ v.as).obj (R.objOf x) :=
        eqToIso (congrArg R.objOf hx') ≪≫ (R.naturality v.as).app ⟨⟨x⟩⟩
      have hwc : (tS₂.app b).toFunctor.map ic.hom.fst ≫
          (tS₂.naturality v).hom.toNatTrans.app (R.objOf x).fst ≫
          (Z_st.toSchPseudofunctor.map v).toFunctor.map (R.objOf x).iso.hom ≫
          (tS₁.naturality v).inv.toNatTrans.app (R.objOf x).snd =
          (R.objOf x').iso.hom ≫ (tS₁.app b).toFunctor.map ic.hom.snd := by
        have h2fp : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} tS₂ tS₁ v.as).obj (R.objOf x)).iso.hom =
            (tS₂.naturality v).hom.toNatTrans.app (R.objOf x).fst ≫
            (Z_st.toSchPseudofunctor.map v).toFunctor.map (R.objOf x).iso.hom ≫
            (tS₁.naturality v).inv.toNatTrans.app (R.objOf x).snd := by
          rfl
        have hw := ic.hom.w
        rw [h2fp] at hw
        exact hw
      let u₁ : (mz₂.app a).toFunctor.obj f ⟶ (R.objOf x).fst :=
        homOfEq (yoneda.obj T₂) (hfst a f).symm
      let w₁ : (R.objOf x).snd ⟶ (mz₁.app a).toFunctor.obj f :=
        homOfEq (yoneda.obj T₁) (hsnd a f)
      let u₂ : (mz₂.app b).toFunctor.obj f' ⟶ (R.objOf x').fst :=
        homOfEq (yoneda.obj T₂) (hfst b f').symm
      let w₂ : (R.objOf x').snd ⟶ (mz₁.app b).toFunctor.obj f' :=
        homOfEq (yoneda.obj T₁) (hsnd b f')
      have h1 : ((mz₂.vcomp tS₂).naturality v).hom.toNatTrans.app f =
          (tS₂.app b).toFunctor.map ((mz₂.naturality v).hom.toNatTrans.app f) ≫
            (tS₂.naturality v).hom.toNatTrans.app ((mz₂.app a).toFunctor.obj f) :=
        Pseudofunctor.StrongTrans.comp_naturality_hom_app mz₂ tS₂ v f
      have h2 : ((mz₁.vcomp tS₁).naturality v).hom.toNatTrans.app f =
          (tS₁.app b).toFunctor.map ((mz₁.naturality v).hom.toNatTrans.app f) ≫
            (tS₁.naturality v).hom.toNatTrans.app ((mz₁.app a).toFunctor.obj f) :=
        Pseudofunctor.StrongTrans.comp_naturality_hom_app mz₁ tS₁ v f
      have hn1 : (tS₂.app b).toFunctor.map (((schemeStack T₂).toSchPseudofunctor.map v).toFunctor.map u₁) ≫
          (tS₂.naturality v).hom.toNatTrans.app (R.objOf x).fst =
          (tS₂.naturality v).hom.toNatTrans.app ((mz₂.app a).toFunctor.obj f) ≫
          (Z_st.toSchPseudofunctor.map v).toFunctor.map ((tS₂.app a).toFunctor.map u₁) :=
        (Cat.Hom.toNatIso (tS₂.naturality v)).hom.naturality u₁
      have hn2 : (tS₁.app b).toFunctor.map (((schemeStack T₁).toSchPseudofunctor.map v).toFunctor.map w₁) ≫
          (tS₁.naturality v).hom.toNatTrans.app ((mz₁.app a).toFunctor.obj f) =
          (tS₁.naturality v).hom.toNatTrans.app (R.objOf x).snd ≫
          (Z_st.toSchPseudofunctor.map v).toFunctor.map ((tS₁.app a).toFunctor.map w₁) :=
        (Cat.Hom.toNatIso (tS₁.naturality v)).hom.naturality w₁
      have hinv : (tS₁.naturality v).hom.toNatTrans.app ((mz₁.app a).toFunctor.obj f) ≫
          (tS₁.naturality v).inv.toNatTrans.app ((mz₁.app a).toFunctor.obj f) = 𝟙 _ :=
        (Cat.Hom.toNatIso (tS₁.naturality v)).hom_inv_id_app _
      have hstep2 : (Z_st.toSchPseudofunctor.map v).toFunctor.map ((tS₁.app a).toFunctor.map w₁) ≫
          (tS₁.naturality v).inv.toNatTrans.app ((mz₁.app a).toFunctor.obj f) =
          (tS₁.naturality v).inv.toNatTrans.app (R.objOf x).snd ≫
            (tS₁.app b).toFunctor.map (((schemeStack T₁).toSchPseudofunctor.map v).toFunctor.map w₁) := by
        apply (cancel_epi ((tS₁.naturality v).hom.toNatTrans.app (R.objOf x).snd)).1
        have hinv_snd : (tS₁.naturality v).hom.toNatTrans.app (R.objOf x).snd ≫
            (tS₁.naturality v).inv.toNatTrans.app (R.objOf x).snd = 𝟙 _ :=
          (Cat.Hom.toNatIso (tS₁.naturality v)).hom_inv_id_app _
        rw [reassoc_of% hinv_snd]
        apply (cancel_mono ((tS₁.naturality v).hom.toNatTrans.app ((mz₁.app a).toFunctor.obj f))).1
        have hinv' : (tS₁.naturality v).inv.toNatTrans.app ((mz₁.app a).toFunctor.obj f) ≫
            (tS₁.naturality v).hom.toNatTrans.app ((mz₁.app a).toFunctor.obj f) = 𝟙 _ :=
          (Cat.Hom.toNatIso (tS₁.naturality v)).inv_hom_id_app _
        simp only [Category.assoc, hinv']
        exact (congrArg (_ ≫ ·) (Category.comp_id _)).trans hn2.symm
      have hgoal1 :
          ((tS₂.app b).toFunctor.map u₂ ≫ (R.objOf x').iso.hom ≫ (tS₁.app b).toFunctor.map w₂) ≫
            ((tS₁.app b).toFunctor.map ((mz₁.naturality v).hom.toNatTrans.app f) ≫
              (tS₁.naturality v).hom.toNatTrans.app ((mz₁.app a).toFunctor.obj f)) =
          ((tS₂.app b).toFunctor.map ((mz₂.naturality v).hom.toNatTrans.app f) ≫
              (tS₂.naturality v).hom.toNatTrans.app ((mz₂.app a).toFunctor.obj f)) ≫
            (Z_st.toSchPseudofunctor.map v).toFunctor.map
              ((tS₂.app a).toFunctor.map u₁ ≫ (R.objOf x).iso.hom ≫ (tS₁.app a).toFunctor.map w₁) := by
        rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
        apply (cancel_mono ((tS₁.naturality v).inv.toNatTrans.app ((mz₁.app a).toFunctor.obj f))).1
        simp only [Category.assoc, hinv]
        rw [← reassoc_of% hn1, hstep2, ← CategoryTheory.Functor.map_comp_assoc]
        have hid' : (tS₁.app b).toFunctor.map (w₂ ≫ (mz₁.naturality v).hom.toNatTrans.app f) ≫
            𝟙 (((schemeStack T₁).toSchPseudofunctor.map v ≫ tS₁.app b).toFunctor.obj
              ((mz₁.app a).toFunctor.obj f)) =
            (tS₁.app b).toFunctor.map (w₂ ≫ (mz₁.naturality v).hom.toNatTrans.app f) :=
          Category.comp_id _
        rw [hid', ← CategoryTheory.Functor.map_comp_assoc]
        have hd1 : (mz₂.naturality v).hom.toNatTrans.app f ≫
            ((schemeStack T₂).toSchPseudofunctor.map v).toFunctor.map u₁ =
            u₂ ≫ ic.hom.fst := Discrete.hom_eq
        have hd2 : w₂ ≫ (mz₁.naturality v).hom.toNatTrans.app f =
            ic.hom.snd ≫ ((schemeStack T₁).toSchPseudofunctor.map v).toFunctor.map w₁ :=
          Discrete.hom_eq
        have hR1 : (tS₂.app b).toFunctor.map ((mz₂.naturality v).hom.toNatTrans.app f ≫
              ((schemeStack T₂).toSchPseudofunctor.map v).toFunctor.map u₁) ≫
              (tS₂.naturality v).hom.toNatTrans.app (R.objOf x).fst ≫
              (Z_st.toSchPseudofunctor.map v).toFunctor.map (R.objOf x).iso.hom ≫
              (tS₁.naturality v).inv.toNatTrans.app (R.objOf x).snd ≫
              (tS₁.app b).toFunctor.map (((schemeStack T₁).toSchPseudofunctor.map v).toFunctor.map w₁) =
            (tS₂.app b).toFunctor.map u₂ ≫
              (R.objOf x').iso.hom ≫
              (tS₁.app b).toFunctor.map (w₂ ≫ (mz₁.naturality v).hom.toNatTrans.app f) := by
          let k := (tS₂.naturality v).hom.toNatTrans.app (R.objOf x).fst ≫
            (Z_st.toSchPseudofunctor.map v).toFunctor.map (R.objOf x).iso.hom ≫
            (tS₁.naturality v).inv.toNatTrans.app (R.objOf x).snd ≫
            (tS₁.app b).toFunctor.map (((schemeStack T₁).toSchPseudofunctor.map v).toFunctor.map w₁)
          have h1' := congrArg (fun m => (tS₂.app b).toFunctor.map m ≫ k) hd1
          have h2' := congrArg (fun m => m ≫ k) ((tS₂.app b).toFunctor.map_comp u₂ ic.hom.fst)
          have h3' := Category.assoc ((tS₂.app b).toFunctor.map u₂) ((tS₂.app b).toFunctor.map ic.hom.fst) k
          have hwc_a : (tS₂.app b).toFunctor.map ic.hom.fst ≫ k =
              (R.objOf x').iso.hom ≫
              (tS₁.app b).toFunctor.map ic.hom.snd ≫
              (tS₁.app b).toFunctor.map (((schemeStack T₁).toSchPseudofunctor.map v).toFunctor.map w₁) := by
            let tail := (tS₁.app b).toFunctor.map (((schemeStack T₁).toSchPseudofunctor.map v).toFunctor.map w₁)
            have h0 := congrArg (· ≫ tail) hwc
            have hL1 := Category.assoc ((tS₂.app b).toFunctor.map ic.hom.fst)
              ((tS₂.naturality v).hom.toNatTrans.app (R.objOf x).fst ≫
                (Z_st.toSchPseudofunctor.map v).toFunctor.map (R.objOf x).iso.hom ≫
                (tS₁.naturality v).inv.toNatTrans.app (R.objOf x).snd) tail
            have hL2 := Category.assoc ((tS₂.naturality v).hom.toNatTrans.app (R.objOf x).fst)
              ((Z_st.toSchPseudofunctor.map v).toFunctor.map (R.objOf x).iso.hom ≫
                (tS₁.naturality v).inv.toNatTrans.app (R.objOf x).snd) tail
            have hL3 := Category.assoc
              ((Z_st.toSchPseudofunctor.map v).toFunctor.map (R.objOf x).iso.hom)
              ((tS₁.naturality v).inv.toNatTrans.app (R.objOf x).snd) tail
            have hR0 := Category.assoc (R.objOf x').iso.hom ((tS₁.app b).toFunctor.map ic.hom.snd) tail
            exact (congrArg ((tS₂.app b).toFunctor.map ic.hom.fst ≫ ·)
              ((congrArg ((tS₂.naturality v).hom.toNatTrans.app (R.objOf x).fst ≫ ·) hL3.symm).trans hL2.symm)).trans
              (hL1.symm.trans (h0.trans hR0))
          have h4' : (tS₁.app b).toFunctor.map ic.hom.snd ≫
              (tS₁.app b).toFunctor.map (((schemeStack T₁).toSchPseudofunctor.map v).toFunctor.map w₁) =
              (tS₁.app b).toFunctor.map (w₂ ≫ (mz₁.naturality v).hom.toNatTrans.app f) :=
            ((tS₁.app b).toFunctor.map_comp _ _).symm.trans (congrArg (tS₁.app b).toFunctor.map hd2.symm)
          exact h1'.trans (h2'.trans (h3'.trans (congrArg ((tS₂.app b).toFunctor.map u₂ ≫ ·)
            (hwc_a.trans (congrArg ((R.objOf x').iso.hom ≫ ·) h4')))))
        exact hR1.symm
      change ((tS₂.app b).toFunctor.map u₂ ≫ (R.objOf x').iso.hom ≫ (tS₁.app b).toFunctor.map w₂) ≫
          ((mz₁.vcomp tS₁).naturality v).hom.toNatTrans.app f =
        ((mz₂.vcomp tS₂).naturality v).hom.toNatTrans.app f ≫
          (Z_st.toSchPseudofunctor.map v).toFunctor.map
            ((tS₂.app a).toFunctor.map u₁ ≫ (R.objOf x).iso.hom ≫ (tS₁.app a).toFunctor.map w₁)
      exact (congrArg (_ ≫ ·) h2).trans (hgoal1.trans (congrArg (· ≫ _) h1.symm)) }⟩

end HodgeAtoms.Stack
