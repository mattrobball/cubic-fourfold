module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_scalar_comparison_components_public.totalStackEquivarianceApp
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_native_action.api
import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImageDescent

@[expose] public noncomputable section

open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι forget cartesianLift)

namespace HodgeAtoms.Stack

universe vc uc w

variable {C : Type uc} [Category.{vc} C]
  {R : Cᵒᵖ ⥤ CommRingCat.{w}}
  {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, w + 1}}
  {P Q : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{w, w + 1}}
  {J : GrothendieckTopology X.CoGrothendieck}
  {hR : Presheaf.IsSheaf J ((forget X).op ⋙ R)}
  (LP : StructureSheafLinearPicardStack J ⟨(forget X).op ⋙ R, hR⟩ P)
  (LQ : StructureSheafLinearPicardStack J ⟨(forget X).op ⋙ R, hR⟩ Q)
  (F : PicardStackMorphism P Q
    (fun c => LP.monoidal c.as.unop) (fun c => LQ.monoidal c.as.unop)
    (fun c => LP.symmetric c.as.unop) (fun c => LQ.symmetric c.as.unop)
    (fun f => LP.restrictionMonoidal f) (fun f => LQ.restrictionMonoidal f))
  (K : PicardStackScalarCompatibility LP LQ F)

set_option quotPrecheck false

set_option hygiene false in
local notation "D(" P ")" =>
  TauCeti.Stack.twoFiberProduct.{w+1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P)

local notation "Fₑ" => totalStackMorphism F.toStrongTrans
local notation "γ(" L ")" => nativeScalarAction L
local notation "Dₑ" => scalarDomainMorphism F.toStrongTrans

private theorem hom_eq_of_cast {𝒞 : Type*} [Category 𝒞]
    {X X' Y Y' : 𝒞} (hX : X = X') (hY : Y = Y')
    {f g : X ⟶ Y} {f' g' : X' ⟶ Y'}
    (hf : HEq f f') (hg : HEq g g') (h : f' = g') : f = g := by
  subst hX; subst hY; subst h
  exact eq_of_heq (hf.trans hg.symm)

set_option backward.isDefEq.respectTransparency false in
private theorem fibre_scalar
    (T : LocallyDiscrete Cᵒᵖ) {a b : (D(P)).obj T} (k : a ⟶ b) :
    let x := (ι X T.as.unop).obj a.snd.base
    let f := (ι X T.as.unop).map k.snd.base
    let O : Sheaf J CommRingCat := ⟨(forget X).op ⋙ R, hR⟩
    let s := (O.obj.map f.op) b.fst.1.as
    (LP.scalar x s ⋙ (F.toStrongTrans.app ⟨op x⟩).toFunctor).map k.snd.fiber ≫
        (K.scalarIso x s).hom.app ((P.map f.op.toLoc).toFunctor.obj b.snd.fiber) =
      (K.scalarIso x s).hom.app a.snd.fiber ≫
        ((F.toStrongTrans.app ⟨op x⟩).toFunctor ⋙ LQ.scalar x s).map k.snd.fiber := by
  dsimp only
  let x := (ι X T.as.unop).obj a.snd.base
  let f := (ι X T.as.unop).map k.snd.base
  let O : Sheaf J CommRingCat := ⟨(forget X).op ⋙ R, hR⟩
  let s := (O.obj.map f.op) b.fst.1.as
  with_unfolding_all
    exact (K.scalarIso x s).hom.naturality k.snd.fiber

set_option backward.isDefEq.respectTransparency false in
private theorem fibre_restriction
    (T : LocallyDiscrete Cᵒᵖ) {a b : (D(P)).obj T} (k : a ⟶ b) :
    let x := (ι X T.as.unop).obj a.snd.base
    let y := (ι X T.as.unop).obj b.snd.base
    let f := (ι X T.as.unop).map k.snd.base
    let O : Sheaf J CommRingCat := ⟨(forget X).op ⋙ R, hR⟩
    let s := (O.obj.map f.op) b.fst.1.as
    (F.toStrongTrans.app ⟨op x⟩).toFunctor.map
        ((LP.scalarRestriction f b.fst.1.as).inv.app b.snd.fiber) ≫
      (F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app
        ((LP.scalar y b.fst.1.as).obj b.snd.fiber) ≫
      (Q.map f.op.toLoc).toFunctor.map
        ((K.scalarIso y b.fst.1.as).hom.app b.snd.fiber) =
    (K.scalarIso x s).hom.app ((P.map f.op.toLoc).toFunctor.obj b.snd.fiber) ≫
      (LQ.scalar x s).map
        ((F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app b.snd.fiber) ≫
      (LQ.scalarRestriction f b.fst.1.as).inv.app
        ((F.toStrongTrans.app ⟨op y⟩).toFunctor.obj b.snd.fiber) := by
  dsimp only
  let x := (ι X T.as.unop).obj a.snd.base
  let y := (ι X T.as.unop).obj b.snd.base
  let f := (ι X T.as.unop).map k.snd.base
  let O : Sheaf J CommRingCat := ⟨(forget X).op ⋙ R, hR⟩
  let s := (O.obj.map f.op) b.fst.1.as
  change
      (F.toStrongTrans.app ⟨op x⟩).toFunctor.map
          ((LP.scalarRestriction f b.fst.1.as).inv.app b.snd.fiber) ≫
        (F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app
          ((LP.scalar y b.fst.1.as).obj b.snd.fiber) ≫
        (Q.map f.op.toLoc).toFunctor.map
          ((K.scalarIso y b.fst.1.as).hom.app b.snd.fiber) =
      (K.scalarIso x s).hom.app ((P.map f.op.toLoc).toFunctor.obj b.snd.fiber) ≫
        (LQ.scalar x s).map
          ((F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app b.snd.fiber) ≫
        (LQ.scalarRestriction f b.fst.1.as).inv.app
          ((F.toStrongTrans.app ⟨op y⟩).toFunctor.obj b.snd.fiber)
  have hK := K.restriction f b.fst.1.as b.snd.fiber
  have hK' :
      (F.toStrongTrans.app ⟨op x⟩).toFunctor.map
          ((LP.scalarRestriction f b.fst.1.as).hom.app b.snd.fiber) ≫
        (K.scalarIso x s).hom.app ((P.map f.op.toLoc).toFunctor.obj b.snd.fiber) ≫
        (LQ.scalar x s).map
          ((F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app b.snd.fiber) ≫
        (LQ.scalarRestriction f b.fst.1.as).inv.app
          ((F.toStrongTrans.app ⟨op y⟩).toFunctor.obj b.snd.fiber) =
      (F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app
          ((LP.scalar y b.fst.1.as).obj b.snd.fiber) ≫
        (Q.map f.op.toLoc).toFunctor.map
          ((K.scalarIso y b.fst.1.as).hom.app b.snd.fiber) := by
    have hComp := congrArg
      (fun m => m ≫ (LQ.scalarRestriction f b.fst.1.as).inv.app
        ((F.toStrongTrans.app ⟨op y⟩).toFunctor.obj b.snd.fiber)) hK
    have hComp' :
        (F.toStrongTrans.app ⟨op x⟩).toFunctor.map
            ((LP.scalarRestriction f b.fst.1.as).hom.app b.snd.fiber) ≫
          (K.scalarIso x s).hom.app ((P.map f.op.toLoc).toFunctor.obj b.snd.fiber) ≫
          (LQ.scalar x s).map
            ((F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app b.snd.fiber) ≫
          (LQ.scalarRestriction f b.fst.1.as).inv.app
            ((F.toStrongTrans.app ⟨op y⟩).toFunctor.obj b.snd.fiber) =
        ((F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app
            ((LP.scalar y b.fst.1.as).obj b.snd.fiber) ≫
          (Q.map f.op.toLoc).toFunctor.map
            ((K.scalarIso y b.fst.1.as).hom.app b.snd.fiber)) ≫
          𝟙 ((LQ.scalar y b.fst.1.as ⋙ (Q.map f.op.toLoc).toFunctor).obj
            ((F.toStrongTrans.app ⟨op y⟩).toFunctor.obj b.snd.fiber)) := by
      with_unfolding_all
        simpa only [x, y, s, O, Functor.comp_map, Category.assoc,
          Iso.hom_inv_id_app] using hComp
    exact hComp'.trans (CategoryTheory.Category.comp_id _)
  calc
    _ = (F.toStrongTrans.app ⟨op x⟩).toFunctor.map
          ((LP.scalarRestriction f b.fst.1.as).inv.app b.snd.fiber) ≫
        ((F.toStrongTrans.app ⟨op x⟩).toFunctor.map
          ((LP.scalarRestriction f b.fst.1.as).hom.app b.snd.fiber) ≫
          (K.scalarIso x s).hom.app ((P.map f.op.toLoc).toFunctor.obj b.snd.fiber) ≫
          (LQ.scalar x s).map
            ((F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app b.snd.fiber) ≫
          (LQ.scalarRestriction f b.fst.1.as).inv.app
            ((F.toStrongTrans.app ⟨op y⟩).toFunctor.obj b.snd.fiber)) := by
      rw [hK'.symm]
    _ = _ := by
      simp only [← Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app]
      rw [(F.toStrongTrans.app ⟨op x⟩).toFunctor.map_id]
      simp only [CategoryTheory.Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem fibre_paste
    (T : LocallyDiscrete Cᵒᵖ) {a b : (D(P)).obj T} (k : a ⟶ b)
    (sa : ((forget X).op ⋙ R).obj (op ((ι X T.as.unop).obj a.snd.base)))
    (hsa : sa = ((forget X).op ⋙ R).map ((ι X T.as.unop).map k.snd.base).op b.fst.1.as) :
    let x := (ι X T.as.unop).obj a.snd.base
    let y := (ι X T.as.unop).obj b.snd.base
    let f := (ι X T.as.unop).map k.snd.base
    ((F.toStrongTrans.app ⟨op x⟩).toFunctor.map
        (((LP.scalar x sa).map k.snd.fiber ≫
          eqToHom (congrArg (fun t => (LP.scalar x t).obj
            ((P.map f.op.toLoc).toFunctor.obj b.snd.fiber)) hsa)) ≫
          (LP.scalarRestriction f b.fst.1.as).inv.app b.snd.fiber) ≫
      (F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app
        ((LP.scalar y b.fst.1.as).obj b.snd.fiber)) ≫
      (Q.map f.op.toLoc).toFunctor.map
        ((K.scalarIso y b.fst.1.as).hom.app b.snd.fiber) =
    (K.scalarIso x sa).hom.app a.snd.fiber ≫
      (((LQ.scalar x sa).map
          ((F.toStrongTrans.app ⟨op x⟩).toFunctor.map k.snd.fiber ≫
            (F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app b.snd.fiber) ≫
        eqToHom (congrArg (fun t => (LQ.scalar x t).obj
          ((Q.map f.op.toLoc).toFunctor.obj
            ((F.toStrongTrans.app ⟨op y⟩).toFunctor.obj b.snd.fiber))) hsa)) ≫
        (LQ.scalarRestriction f b.fst.1.as).inv.app
          ((F.toStrongTrans.app ⟨op y⟩).toFunctor.obj b.snd.fiber)) := by
  dsimp only
  subst hsa
  let x := (ι X T.as.unop).obj a.snd.base
  let y := (ι X T.as.unop).obj b.snd.base
  let f := (ι X T.as.unop).map k.snd.base
  let O : Sheaf J CommRingCat := ⟨(forget X).op ⋙ R, hR⟩
  let s := (O.obj.map f.op) b.fst.1.as
  have hnat :
      (LP.scalar x s ⋙ (F.toStrongTrans.app ⟨op x⟩).toFunctor).map k.snd.fiber ≫
          (K.scalarIso x s).hom.app ((P.map f.op.toLoc).toFunctor.obj b.snd.fiber) =
        (K.scalarIso x s).hom.app a.snd.fiber ≫
          ((F.toStrongTrans.app ⟨op x⟩).toFunctor ⋙ LQ.scalar x s).map k.snd.fiber :=
    fibre_scalar LP LQ F K T k
  have hres :
      (F.toStrongTrans.app ⟨op x⟩).toFunctor.map
          ((LP.scalarRestriction f b.fst.1.as).inv.app b.snd.fiber) ≫
        (F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app
          ((LP.scalar y b.fst.1.as).obj b.snd.fiber) ≫
        (Q.map f.op.toLoc).toFunctor.map
          ((K.scalarIso y b.fst.1.as).hom.app b.snd.fiber) =
      (K.scalarIso x s).hom.app ((P.map f.op.toLoc).toFunctor.obj b.snd.fiber) ≫
        (LQ.scalar x s).map
          ((F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app b.snd.fiber) ≫
        (LQ.scalarRestriction f b.fst.1.as).inv.app
          ((F.toStrongTrans.app ⟨op y⟩).toFunctor.obj b.snd.fiber) :=
    fibre_restriction LP LQ F K T k
  simp only [eqToHom_refl, Category.comp_id, Category.assoc]
  change
      (F.toStrongTrans.app ⟨op x⟩).toFunctor.map
          (((LP.scalar x s).map k.snd.fiber) ≫
            (LP.scalarRestriction f b.fst.1.as).inv.app b.snd.fiber) ≫
        (F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app
          ((LP.scalar y b.fst.1.as).obj b.snd.fiber) ≫
        (Q.map f.op.toLoc).toFunctor.map
          ((K.scalarIso y b.fst.1.as).hom.app b.snd.fiber) =
      (K.scalarIso x s).hom.app a.snd.fiber ≫
        (LQ.scalar x s).map
          ((F.toStrongTrans.app ⟨op x⟩).toFunctor.map k.snd.fiber ≫
            (F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app b.snd.fiber) ≫
        (LQ.scalarRestriction f b.fst.1.as).inv.app
          ((F.toStrongTrans.app ⟨op y⟩).toFunctor.obj b.snd.fiber)
  calc
    _ = (F.toStrongTrans.app ⟨op x⟩).toFunctor.map ((LP.scalar x s).map k.snd.fiber) ≫
          (F.toStrongTrans.app ⟨op x⟩).toFunctor.map
            ((LP.scalarRestriction f b.fst.1.as).inv.app b.snd.fiber) ≫
          (F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app
            ((LP.scalar y b.fst.1.as).obj b.snd.fiber) ≫
          (Q.map f.op.toLoc).toFunctor.map
            ((K.scalarIso y b.fst.1.as).hom.app b.snd.fiber) := by
      simpa only [Category.assoc] using
        congrArg
          (fun m => m ≫
            (F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app
              ((LP.scalar y b.fst.1.as).obj b.snd.fiber) ≫
            (Q.map f.op.toLoc).toFunctor.map
              ((K.scalarIso y b.fst.1.as).hom.app b.snd.fiber))
          ((F.toStrongTrans.app ⟨op x⟩).toFunctor.map_comp
            ((LP.scalar x s).map k.snd.fiber)
            ((LP.scalarRestriction f b.fst.1.as).inv.app b.snd.fiber))
    _ = (F.toStrongTrans.app ⟨op x⟩).toFunctor.map ((LP.scalar x s).map k.snd.fiber) ≫
          (K.scalarIso x s).hom.app ((P.map f.op.toLoc).toFunctor.obj b.snd.fiber) ≫
          (LQ.scalar x s).map
            ((F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app b.snd.fiber) ≫
          (LQ.scalarRestriction f b.fst.1.as).inv.app
            ((F.toStrongTrans.app ⟨op y⟩).toFunctor.obj b.snd.fiber) := by
      simpa only [Category.assoc] using
        congrArg
          (fun m => (F.toStrongTrans.app ⟨op x⟩).toFunctor.map
            ((LP.scalar x s).map k.snd.fiber) ≫ m) hres
    _ = (K.scalarIso x s).hom.app a.snd.fiber ≫
          (LQ.scalar x s).map
            ((F.toStrongTrans.app ⟨op x⟩).toFunctor.map k.snd.fiber) ≫
          (LQ.scalar x s).map
            ((F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app b.snd.fiber) ≫
          (LQ.scalarRestriction f b.fst.1.as).inv.app
            ((F.toStrongTrans.app ⟨op y⟩).toFunctor.obj b.snd.fiber) := by
      simpa only [Functor.comp_map, Category.assoc] using
        congrArg
          (fun m => m ≫
            (LQ.scalar x s).map
              ((F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app b.snd.fiber) ≫
            (LQ.scalarRestriction f b.fst.1.as).inv.app
              ((F.toStrongTrans.app ⟨op y⟩).toFunctor.obj b.snd.fiber)) hnat
    _ = _ := by
      simpa only [Category.assoc] using
        congrArg
          (fun m => (K.scalarIso x s).hom.app a.snd.fiber ≫ m ≫
            (LQ.scalarRestriction f b.fst.1.as).inv.app
              ((F.toStrongTrans.app ⟨op y⟩).toFunctor.obj b.snd.fiber))
          ((LQ.scalar x s).map_comp
            ((F.toStrongTrans.app ⟨op x⟩).toFunctor.map k.snd.fiber)
            ((F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app b.snd.fiber)).symm

set_option backward.isDefEq.respectTransparency false in
private theorem fibre_obj_L (T : LocallyDiscrete Cᵒᵖ) (a : (D(P)).obj T) :
    let Q_T := (ι X T.as.unop).op.toPseudofunctor.comp Q
    let x := (ι X T.as.unop).obj a.snd.base
    (((γ(LP)) ≫ Fₑ).app T).toFunctor.obj a =
      (ι Q_T a.snd.base).obj
        ((F.toStrongTrans.app ⟨op x⟩).toFunctor.obj ((LP.scalar x a.fst.1.as).obj a.snd.fiber)) :=
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem fibre_obj_R (T : LocallyDiscrete Cᵒᵖ) (a : (D(P)).obj T) :
    let Q_T := (ι X T.as.unop).op.toPseudofunctor.comp Q
    let x := (ι X T.as.unop).obj a.snd.base
    ((Dₑ ≫ γ(LQ)).app T).toFunctor.obj a =
      (ι Q_T a.snd.base).obj
        ((LQ.scalar x a.fst.1.as).obj ((F.toStrongTrans.app ⟨op x⟩).toFunctor.obj a.snd.fiber)) :=
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem fibre_heq_equiv (T : LocallyDiscrete Cᵒᵖ) (a : (D(P)).obj T) :
    let Q_T := (ι X T.as.unop).op.toPseudofunctor.comp Q
    let x := (ι X T.as.unop).obj a.snd.base
    HEq (totalStackEquivarianceApp LP LQ F K T a).hom
      ((ι Q_T a.snd.base).map ((K.scalarIso x a.fst.1.as).hom.app a.snd.fiber)) :=
  HEq.rfl

set_option backward.isDefEq.respectTransparency false in
private theorem fibre_m1_eq
    (T : LocallyDiscrete Cᵒᵖ) {a b : (D(P)).obj T} (k : a ⟶ b)
    (hsrc : a.fst.1.as =
      ((forget X).op ⋙ R).map ((ι X T.as.unop).map k.snd.base).op b.fst.1.as) :
    let Q_T := (ι X T.as.unop).op.toPseudofunctor.comp Q
    let x := (ι X T.as.unop).obj a.snd.base
    let y := (ι X T.as.unop).obj b.snd.base
    let f := (ι X T.as.unop).map k.snd.base
    ((((γ(LP)) ≫ Fₑ).app T).toFunctor.map k :
      (ι Q_T a.snd.base).obj
          ((F.toStrongTrans.app ⟨op x⟩).toFunctor.obj ((LP.scalar x a.fst.1.as).obj a.snd.fiber)) ⟶
        (ι Q_T b.snd.base).obj
          ((F.toStrongTrans.app ⟨op y⟩).toFunctor.obj ((LP.scalar y b.fst.1.as).obj b.snd.fiber))) =
      Pseudofunctor.CoGrothendieck.Hom.mk (F := Q_T)
        (X := (ι Q_T a.snd.base).obj
          ((F.toStrongTrans.app ⟨op x⟩).toFunctor.obj ((LP.scalar x a.fst.1.as).obj a.snd.fiber)))
        (Y := (ι Q_T b.snd.base).obj
          ((F.toStrongTrans.app ⟨op y⟩).toFunctor.obj ((LP.scalar y b.fst.1.as).obj b.snd.fiber)))
        k.snd.base
        ((F.toStrongTrans.app ⟨op x⟩).toFunctor.map
            (((LP.scalar x a.fst.1.as).map k.snd.fiber ≫
              eqToHom (congrArg (fun t => (LP.scalar x t).obj
                ((P.map f.op.toLoc).toFunctor.obj b.snd.fiber)) hsrc)) ≫
              (LP.scalarRestriction f b.fst.1.as).inv.app b.snd.fiber) ≫
          (F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app
            ((LP.scalar y b.fst.1.as).obj b.snd.fiber)) := by
  dsimp only
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
  simp only [eqToHom_refl, Category.comp_id]
  have hact := nativeScalarAction_map LP T k hsrc
  obtain ⟨_, hact_f⟩ := (Pseudofunctor.CoGrothendieck.Hom.ext_iff _ _).mp hact
  simp only [eqToHom_refl, Category.comp_id] at hact_f
  change (F.toStrongTrans.app ⟨op ((ι X T.as.unop).obj a.snd.base)⟩).toFunctor.map
        (((γ(LP)).app T).toFunctor.map k).fiber ≫
      (F.toStrongTrans.naturality ((ι X T.as.unop).map k.snd.base).op.toLoc).hom.toNatTrans.app
        ((LP.scalar ((ι X T.as.unop).obj b.snd.base) b.fst.1.as).obj b.snd.fiber) = _
  rw [hact_f]

set_option backward.isDefEq.respectTransparency false in
private theorem fibre_m1
    (T : LocallyDiscrete Cᵒᵖ) {a b : (D(P)).obj T} (k : a ⟶ b)
    (hsrc : a.fst.1.as =
      ((forget X).op ⋙ R).map ((ι X T.as.unop).map k.snd.base).op b.fst.1.as) :
    let Q_T := (ι X T.as.unop).op.toPseudofunctor.comp Q
    let x := (ι X T.as.unop).obj a.snd.base
    let y := (ι X T.as.unop).obj b.snd.base
    let f := (ι X T.as.unop).map k.snd.base
    HEq ((((γ(LP)) ≫ Fₑ).app T).toFunctor.map k)
      (Pseudofunctor.CoGrothendieck.Hom.mk (F := Q_T)
        (X := (ι Q_T a.snd.base).obj
          ((F.toStrongTrans.app ⟨op x⟩).toFunctor.obj ((LP.scalar x a.fst.1.as).obj a.snd.fiber)))
        (Y := (ι Q_T b.snd.base).obj
          ((F.toStrongTrans.app ⟨op y⟩).toFunctor.obj ((LP.scalar y b.fst.1.as).obj b.snd.fiber)))
        k.snd.base
        ((F.toStrongTrans.app ⟨op x⟩).toFunctor.map
            (((LP.scalar x a.fst.1.as).map k.snd.fiber ≫
              eqToHom (congrArg (fun t => (LP.scalar x t).obj
                ((P.map f.op.toLoc).toFunctor.obj b.snd.fiber)) hsrc)) ≫
              (LP.scalarRestriction f b.fst.1.as).inv.app b.snd.fiber) ≫
          (F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app
            ((LP.scalar y b.fst.1.as).obj b.snd.fiber))) := by
  dsimp only
  exact HEq.rfl.trans (heq_of_eq (fibre_m1_eq LP LQ F T k hsrc))

set_option backward.isDefEq.respectTransparency false in
private theorem fibre_m2
    (T : LocallyDiscrete Cᵒᵖ) {a b : (D(P)).obj T} (k : a ⟶ b)
    (hsrc : a.fst.1.as =
      ((forget X).op ⋙ R).map ((ι X T.as.unop).map k.snd.base).op b.fst.1.as) :
    let Q_T := (ι X T.as.unop).op.toPseudofunctor.comp Q
    let x := (ι X T.as.unop).obj a.snd.base
    let y := (ι X T.as.unop).obj b.snd.base
    let f := (ι X T.as.unop).map k.snd.base
    HEq (((Dₑ ≫ γ(LQ)).app T).toFunctor.map k)
      (Pseudofunctor.CoGrothendieck.Hom.mk (F := Q_T)
        (X := (ι Q_T a.snd.base).obj
          ((LQ.scalar x a.fst.1.as).obj ((F.toStrongTrans.app ⟨op x⟩).toFunctor.obj a.snd.fiber)))
        (Y := (ι Q_T b.snd.base).obj
          ((LQ.scalar y b.fst.1.as).obj ((F.toStrongTrans.app ⟨op y⟩).toFunctor.obj b.snd.fiber)))
        k.snd.base
        (((LQ.scalar x a.fst.1.as).map
            ((F.toStrongTrans.app ⟨op x⟩).toFunctor.map k.snd.fiber ≫
              (F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app b.snd.fiber) ≫
          eqToHom (congrArg (fun t => (LQ.scalar x t).obj
            ((Q.map f.op.toLoc).toFunctor.obj
              ((F.toStrongTrans.app ⟨op y⟩).toFunctor.obj b.snd.fiber))) hsrc)) ≫
          (LQ.scalarRestriction f b.fst.1.as).inv.app
            ((F.toStrongTrans.app ⟨op y⟩).toFunctor.obj b.snd.fiber))) := by
  dsimp only
  have h :
      (((Dₑ ≫ γ(LQ)).app T).toFunctor.map k :
        (ι ((ι X T.as.unop).op.toPseudofunctor.comp Q) a.snd.base).obj
            ((LQ.scalar ((ι X T.as.unop).obj a.snd.base) a.fst.1.as).obj
              ((F.toStrongTrans.app ⟨op ((ι X T.as.unop).obj a.snd.base)⟩).toFunctor.obj a.snd.fiber)) ⟶
          (ι ((ι X T.as.unop).op.toPseudofunctor.comp Q) b.snd.base).obj
            ((LQ.scalar ((ι X T.as.unop).obj b.snd.base) b.fst.1.as).obj
              ((F.toStrongTrans.app ⟨op ((ι X T.as.unop).obj b.snd.base)⟩).toFunctor.obj b.snd.fiber))) =
        Pseudofunctor.CoGrothendieck.Hom.mk (F := (ι X T.as.unop).op.toPseudofunctor.comp Q)
          (X := (ι ((ι X T.as.unop).op.toPseudofunctor.comp Q) a.snd.base).obj
            ((LQ.scalar ((ι X T.as.unop).obj a.snd.base) a.fst.1.as).obj
              ((F.toStrongTrans.app ⟨op ((ι X T.as.unop).obj a.snd.base)⟩).toFunctor.obj a.snd.fiber)))
          (Y := (ι ((ι X T.as.unop).op.toPseudofunctor.comp Q) b.snd.base).obj
            ((LQ.scalar ((ι X T.as.unop).obj b.snd.base) b.fst.1.as).obj
              ((F.toStrongTrans.app ⟨op ((ι X T.as.unop).obj b.snd.base)⟩).toFunctor.obj b.snd.fiber)))
          k.snd.base
          (((LQ.scalar ((ι X T.as.unop).obj a.snd.base) a.fst.1.as).map
              ((F.toStrongTrans.app ⟨op ((ι X T.as.unop).obj a.snd.base)⟩).toFunctor.map k.snd.fiber ≫
                (F.toStrongTrans.naturality ((ι X T.as.unop).map k.snd.base).op.toLoc).hom.toNatTrans.app b.snd.fiber) ≫
            eqToHom (congrArg (fun t => (LQ.scalar ((ι X T.as.unop).obj a.snd.base) t).obj
              ((Q.map ((ι X T.as.unop).map k.snd.base).op.toLoc).toFunctor.obj
                ((F.toStrongTrans.app ⟨op ((ι X T.as.unop).obj b.snd.base)⟩).toFunctor.obj b.snd.fiber))) hsrc)) ≫
            (LQ.scalarRestriction ((ι X T.as.unop).map k.snd.base) b.fst.1.as).inv.app
              ((F.toStrongTrans.app ⟨op ((ι X T.as.unop).obj b.snd.base)⟩).toFunctor.obj b.snd.fiber)) :=
    nativeScalarAction_map LQ T (((Dₑ).app T).toFunctor.map k) hsrc
  exact HEq.rfl.trans (heq_of_eq h)

set_option backward.isDefEq.respectTransparency false in
private theorem fibre_u_eq
    (T : LocallyDiscrete Cᵒᵖ) {a b : (D(P)).obj T} (k : a ⟶ b)
    (hsrc : a.fst.1.as =
      ((forget X).op ⋙ R).map ((ι X T.as.unop).map k.snd.base).op b.fst.1.as) :
    let Q_T := (ι X T.as.unop).op.toPseudofunctor.comp Q
    let x := (ι X T.as.unop).obj a.snd.base
    let y := (ι X T.as.unop).obj b.snd.base
    let f := (ι X T.as.unop).map k.snd.base
    let F₁ :
        (F.toStrongTrans.app ⟨op x⟩).toFunctor.obj ((LP.scalar x a.fst.1.as).obj a.snd.fiber) ⟶
          (Q_T.map k.snd.base.op.toLoc).toFunctor.obj
            ((F.toStrongTrans.app ⟨op y⟩).toFunctor.obj ((LP.scalar y b.fst.1.as).obj b.snd.fiber)) :=
      (F.toStrongTrans.app ⟨op x⟩).toFunctor.map
          (((LP.scalar x a.fst.1.as).map k.snd.fiber ≫
            eqToHom (congrArg (fun t => (LP.scalar x t).obj
              ((P.map f.op.toLoc).toFunctor.obj b.snd.fiber)) hsrc)) ≫
            (LP.scalarRestriction f b.fst.1.as).inv.app b.snd.fiber) ≫
        (F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app
          ((LP.scalar y b.fst.1.as).obj b.snd.fiber)
    let F₂ :
        (LQ.scalar x a.fst.1.as).obj ((F.toStrongTrans.app ⟨op x⟩).toFunctor.obj a.snd.fiber) ⟶
          (Q_T.map k.snd.base.op.toLoc).toFunctor.obj
            ((LQ.scalar y b.fst.1.as).obj ((F.toStrongTrans.app ⟨op y⟩).toFunctor.obj b.snd.fiber)) :=
      ((LQ.scalar x a.fst.1.as).map
          ((F.toStrongTrans.app ⟨op x⟩).toFunctor.map k.snd.fiber ≫
            (F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app b.snd.fiber) ≫
        eqToHom (congrArg (fun t => (LQ.scalar x t).obj
          ((Q.map f.op.toLoc).toFunctor.obj
            ((F.toStrongTrans.app ⟨op y⟩).toFunctor.obj b.snd.fiber))) hsrc)) ≫
        (LQ.scalarRestriction f b.fst.1.as).inv.app
          ((F.toStrongTrans.app ⟨op y⟩).toFunctor.obj b.snd.fiber)
    let u₁ : (ι Q_T a.snd.base).obj
          ((F.toStrongTrans.app ⟨op x⟩).toFunctor.obj ((LP.scalar x a.fst.1.as).obj a.snd.fiber)) ⟶
        (ι Q_T b.snd.base).obj
          ((F.toStrongTrans.app ⟨op y⟩).toFunctor.obj ((LP.scalar y b.fst.1.as).obj b.snd.fiber)) :=
      Pseudofunctor.CoGrothendieck.Hom.mk k.snd.base F₁
    let u₂ : (ι Q_T a.snd.base).obj
          ((LQ.scalar x a.fst.1.as).obj ((F.toStrongTrans.app ⟨op x⟩).toFunctor.obj a.snd.fiber)) ⟶
        (ι Q_T b.snd.base).obj
          ((LQ.scalar y b.fst.1.as).obj ((F.toStrongTrans.app ⟨op y⟩).toFunctor.obj b.snd.fiber)) :=
      Pseudofunctor.CoGrothendieck.Hom.mk k.snd.base F₂
    u₁ ≫ (ι Q_T b.snd.base).map ((K.scalarIso y b.fst.1.as).hom.app b.snd.fiber) =
      (ι Q_T a.snd.base).map ((K.scalarIso x a.fst.1.as).hom.app a.snd.fiber) ≫ u₂ := by
  dsimp only
  let Q_T := (ι X T.as.unop).op.toPseudofunctor.comp Q
  let x := (ι X T.as.unop).obj a.snd.base
  let y := (ι X T.as.unop).obj b.snd.base
  let f := (ι X T.as.unop).map k.snd.base
  let F₁ :
      (F.toStrongTrans.app ⟨op x⟩).toFunctor.obj ((LP.scalar x a.fst.1.as).obj a.snd.fiber) ⟶
        (Q_T.map k.snd.base.op.toLoc).toFunctor.obj
          ((F.toStrongTrans.app ⟨op y⟩).toFunctor.obj ((LP.scalar y b.fst.1.as).obj b.snd.fiber)) :=
    (F.toStrongTrans.app ⟨op x⟩).toFunctor.map
        (((LP.scalar x a.fst.1.as).map k.snd.fiber ≫
          eqToHom (congrArg (fun t => (LP.scalar x t).obj
            ((P.map f.op.toLoc).toFunctor.obj b.snd.fiber)) hsrc)) ≫
          (LP.scalarRestriction f b.fst.1.as).inv.app b.snd.fiber) ≫
      (F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app
        ((LP.scalar y b.fst.1.as).obj b.snd.fiber)
  let F₂ :
      (LQ.scalar x a.fst.1.as).obj ((F.toStrongTrans.app ⟨op x⟩).toFunctor.obj a.snd.fiber) ⟶
        (Q_T.map k.snd.base.op.toLoc).toFunctor.obj
          ((LQ.scalar y b.fst.1.as).obj ((F.toStrongTrans.app ⟨op y⟩).toFunctor.obj b.snd.fiber)) :=
    ((LQ.scalar x a.fst.1.as).map
        ((F.toStrongTrans.app ⟨op x⟩).toFunctor.map k.snd.fiber ≫
          (F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app b.snd.fiber) ≫
      eqToHom (congrArg (fun t => (LQ.scalar x t).obj
        ((Q.map f.op.toLoc).toFunctor.obj
          ((F.toStrongTrans.app ⟨op y⟩).toFunctor.obj b.snd.fiber))) hsrc)) ≫
      (LQ.scalarRestriction f b.fst.1.as).inv.app
        ((F.toStrongTrans.app ⟨op y⟩).toFunctor.obj b.snd.fiber)
  let u₁ : (ι Q_T a.snd.base).obj
        ((F.toStrongTrans.app ⟨op x⟩).toFunctor.obj ((LP.scalar x a.fst.1.as).obj a.snd.fiber)) ⟶
      (ι Q_T b.snd.base).obj
        ((F.toStrongTrans.app ⟨op y⟩).toFunctor.obj ((LP.scalar y b.fst.1.as).obj b.snd.fiber)) :=
    Pseudofunctor.CoGrothendieck.Hom.mk k.snd.base F₁
  let u₂ : (ι Q_T a.snd.base).obj
        ((LQ.scalar x a.fst.1.as).obj ((F.toStrongTrans.app ⟨op x⟩).toFunctor.obj a.snd.fiber)) ⟶
      (ι Q_T b.snd.base).obj
        ((LQ.scalar y b.fst.1.as).obj ((F.toStrongTrans.app ⟨op y⟩).toFunctor.obj b.snd.fiber)) :=
    Pseudofunctor.CoGrothendieck.Hom.mk k.snd.base F₂
  have hL :=
    _root_.Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.comp_ι_map_eq
      (F := Q_T) (b := b.snd.base)
      ((K.scalarIso y b.fst.1.as).hom.app b.snd.fiber) u₁
  have hR :=
    _root_.Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_map_comp_eq
      (F := Q_T) (a := a.snd.base)
      ((K.scalarIso x a.fst.1.as).hom.app a.snd.fiber) u₂
  have hmid :
      (Pseudofunctor.CoGrothendieck.Hom.mk (F := Q_T) k.snd.base
          (F₁ ≫ (Q_T.map k.snd.base.op.toLoc).toFunctor.map
            ((K.scalarIso y b.fst.1.as).hom.app b.snd.fiber)) :
        (ι Q_T a.snd.base).obj
            ((F.toStrongTrans.app ⟨op x⟩).toFunctor.obj ((LP.scalar x a.fst.1.as).obj a.snd.fiber)) ⟶
          (ι Q_T b.snd.base).obj
            ((LQ.scalar y b.fst.1.as).obj ((F.toStrongTrans.app ⟨op y⟩).toFunctor.obj b.snd.fiber))) =
      Pseudofunctor.CoGrothendieck.Hom.mk (F := Q_T) k.snd.base
          ((K.scalarIso x a.fst.1.as).hom.app a.snd.fiber ≫ F₂) := by
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    simp only [eqToHom_refl, Category.comp_id]
    exact fibre_paste LP LQ F K T k a.fst.1.as hsrc
  exact hL.trans (hmid.trans hR.symm)

set_option backward.isDefEq.respectTransparency false in
/-- The fibre components of the two sides of the scalar equivariance naturality
equation agree after the transport specified by their base equality. -/
@[blueprint "total_stack_scalar_comparison_naturality_fibre"]
theorem totalStackScalarComparison_naturality_fibre :
    ∀ (T : LocallyDiscrete Cᵒᵖ) {a b : (D(P)).obj T} (k : a ⟶ b)
      (hbase : ((((γ(LP)) ≫ Fₑ).app T).toFunctor.map k ≫
          (totalStackEquivarianceApp LP LQ F K T b).hom).base =
        ((totalStackEquivarianceApp LP LQ F K T a).hom ≫
          ((Dₑ ≫ γ(LQ)).app T).toFunctor.map k).base),
      ((((γ(LP)) ≫ Fₑ).app T).toFunctor.map k ≫
          (totalStackEquivarianceApp LP LQ F K T b).hom).fiber =
        ((totalStackEquivarianceApp LP LQ F K T a).hom ≫
          ((Dₑ ≫ γ(LQ)).app T).toFunctor.map k).fiber ≫
            eqToHom (hbase ▸ rfl) := by
  intro T a b k hbase
  have hsrc : a.fst.1.as =
      ((forget X).op ⋙ R).map ((ι X T.as.unop).map k.snd.base).op b.fst.1.as := by
    change a.fst.1.as =
      R.map ((forget X).map ((ι X T.as.unop).map k.snd.base)).op b.fst.1.as
    rw [Pseudofunctor.CoGrothendieck.forget_map,
      Pseudofunctor.CoGrothendieck.ι_map_base]
    exact (Discrete.eq_of_hom k.fst.1).trans
      (R.map_id_apply (op T.as.unop) b.fst.1.as).symm
  have hEq :
      (((γ(LP)) ≫ Fₑ).app T).toFunctor.map k ≫ (totalStackEquivarianceApp LP LQ F K T b).hom =
        (totalStackEquivarianceApp LP LQ F K T a).hom ≫ ((Dₑ ≫ γ(LQ)).app T).toFunctor.map k :=
    hom_eq_of_cast
      (fibre_obj_L LP LQ F T a)
      (fibre_obj_R LP LQ F T b)
      (CategoryTheory.heq_comp
        (fibre_obj_L LP LQ F T a)
        (fibre_obj_L LP LQ F T b)
        (fibre_obj_R LP LQ F T b)
        (fibre_m1 LP LQ F T k hsrc)
        (fibre_heq_equiv LP LQ F K T b))
      (CategoryTheory.heq_comp
        (fibre_obj_L LP LQ F T a)
        (fibre_obj_R LP LQ F T a)
        (fibre_obj_R LP LQ F T b)
        (fibre_heq_equiv LP LQ F K T a)
        (fibre_m2 LP LQ F T k hsrc))
      (fibre_u_eq LP LQ F K T k hsrc)
  obtain ⟨_, hfib⟩ := (Pseudofunctor.CoGrothendieck.Hom.ext_iff _ _).mp hEq
  exact hfib

end HodgeAtoms.Stack
