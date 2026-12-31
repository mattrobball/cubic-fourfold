module

import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_modification_fibres_public.nativeScalarOneIsoApp.api
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_modification_fibres_public.nativeScalarZeroIsoApp.api
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_modification_fibres_public.nativeScalarMulIsoApp.api
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_operators.api
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_native_action.api
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_zero_section.api
import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImageDescent
import HodgeAtoms.Nodes.«def».structure_sheaf_linear_picard_stack.scalarOne_fiber_naturality
import HodgeAtoms.Nodes.«def».structure_sheaf_linear_picard_stack.scalarZero_fiber_naturality
import HodgeAtoms.Nodes.«def».structure_sheaf_linear_picard_stack.scalarMul_fiber_naturality

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_modification_fibres_public.nativeScalarMulIsoApp
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_modification_fibres_public.nativeScalarOneIsoApp
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_modification_fibres_public.nativeScalarZeroIsoApp

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite Limits
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι forget cartesianLift)

universe vc uc w

namespace HodgeAtoms.Stack

variable {C : Type uc} [Category.{vc} C]
  (R : Cᵒᵖ ⥤ CommRingCat.{w})
  (X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, w + 1})

variable {R X}
  {P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{w, w + 1}}
  {J : GrothendieckTopology X.CoGrothendieck}
  {hR : Presheaf.IsSheaf J ((Pseudofunctor.CoGrothendieck.forget X).op ⋙ R)}
  (L : StructureSheafLinearPicardStack J ⟨(Pseudofunctor.CoGrothendieck.forget X).op ⋙ R, hR⟩ P)

set_option quotPrecheck false

set_option hygiene false in
local notation "D" => TauCeti.Stack.twoFiberProduct.{w+1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P)

set_option hygiene false in
local notation "prE" => TauCeti.Stack.twoFiberProduct.snd.{w+1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P)
set_option hygiene false in
local notation "D₂" => TauCeti.Stack.twoFiberProduct.{w+1, w, vc, uc} (scalarProdSnd R X) (prE ≫ totalStackProj P)

local notation "E" => totalStack P
local notation "γ" => nativeScalarAction L
local notation "oneAction" => scalarSection true ≫ γ
local notation "zeroAction" => scalarSection false ≫ γ
local notation "zeroProjection" => totalStackProj P ≫ scalarZeroSection L
local notation "productAction" => scalarMultiply ≫ γ
local notation "iteratedAction" => scalarIterate (nativeScalarAction L) ≫ γ




set_option backward.isDefEq.respectTransparency false in
private theorem nativeScalarOne_scaled_aux (T : LocallyDiscrete Cᵒᵖ) {e e' : (E).obj T}
    (k : e ⟶ e') :
    (L.scalarOne ((ι X T.as.unop).obj e.base)).inv.app e.fiber ≫
        (((L.scalar ((ι X T.as.unop).obj e.base) 1).map k.fiber ≫
          eqToHom (congrArg
            (fun s => (L.scalar ((ι X T.as.unop).obj e.base) s).obj
              ((P.map ((ι X T.as.unop).map k.base).op.toLoc).toFunctor.obj e'.fiber))
            (map_one ((⟨(Pseudofunctor.CoGrothendieck.forget X).op ⋙ R, hR⟩ : Sheaf J CommRingCat.{w}).obj.map
              ((ι X T.as.unop).map k.base).op).hom).symm)) ≫
          (L.scalarRestriction ((ι X T.as.unop).map k.base) 1).inv.app e'.fiber) =
      (L.scalarOne ((ι X T.as.unop).obj e.base)).inv.app e.fiber ≫
        (((L.scalar ((ι X T.as.unop).obj e.base) (if true then 1 else 0)).map k.fiber ≫
          eqToHom (congrArg
            (fun s => (L.scalar ((ι X T.as.unop).obj e.base) s).obj
              ((P.map ((ι X T.as.unop).map k.base).op.toLoc).toFunctor.obj e'.fiber))
            (map_one (((Pseudofunctor.CoGrothendieck.forget X).op ⋙ R).map ((ι X T.as.unop).map k.base).op).hom).symm)) ≫
          (L.scalarRestriction ((ι X T.as.unop).map k.base) (if true then 1 else 0)).inv.app
            e'.fiber) :=
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem nativeScalarOne_fiber_aux (T : LocallyDiscrete Cᵒᵖ) {e e' : (E).obj T}
    (k : e ⟶ e') :
    k.fiber ≫ (((ι X T.as.unop).op.toPseudofunctor.comp P).map k.base.op.toLoc).toFunctor.map
        ((L.scalarOne ((ι X T.as.unop).obj e'.base)).inv.app e'.fiber) =
      ((L.scalarOne ((ι X T.as.unop).obj e.base)).inv.app e.fiber ≫
        (((L.scalar ((ι X T.as.unop).obj e.base) (if true then 1 else 0)).map k.fiber ≫
          eqToHom (congrArg
            (fun s => (L.scalar ((ι X T.as.unop).obj e.base) s).obj
              ((P.map ((ι X T.as.unop).map k.base).op.toLoc).toFunctor.obj e'.fiber))
            (map_one (((Pseudofunctor.CoGrothendieck.forget X).op ⋙ R).map ((ι X T.as.unop).map k.base).op).hom).symm)) ≫
          (L.scalarRestriction ((ι X T.as.unop).map k.base) (if true then 1 else 0)).inv.app
            e'.fiber)) := by
  refine Eq.trans (L.scalarOne_fiber_naturality ((ι X T.as.unop).map k.base)
    (q := e'.fiber) k.fiber) ?_
  exact nativeScalarOne_scaled_aux L T k

set_option backward.isDefEq.respectTransparency false in
private theorem nativeScalarOne_left_aux (T : LocallyDiscrete Cᵒᵖ) {e e' : (E).obj T}
    (k : e ⟶ e') :
    (((𝟙 E : E ⟶ E)).app T).toFunctor.map k ≫
      (ι ((ι X T.as.unop).op.toPseudofunctor.comp P) e'.base).map
        ((L.scalarOne ((ι X T.as.unop).obj e'.base)).inv.app e'.fiber) =
    Pseudofunctor.CoGrothendieck.Hom.mk
      (F := ((ι X T.as.unop).op.toPseudofunctor.comp P)) (X := e)
      (Y := (ι ((ι X T.as.unop).op.toPseudofunctor.comp P) e'.base).obj
        ((L.scalar ((ι X T.as.unop).obj e'.base) 1).obj e'.fiber)) k.base
      (k.fiber ≫ (((ι X T.as.unop).op.toPseudofunctor.comp P).map
        k.base.op.toLoc).toFunctor.map
        ((L.scalarOne ((ι X T.as.unop).obj e'.base)).inv.app e'.fiber)) :=
  Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.comp_ι_map_eq
    (F := ((ι X T.as.unop).op.toPseudofunctor.comp P)) (b := e'.base)
    ((L.scalarOne ((ι X T.as.unop).obj e'.base)).inv.app e'.fiber)
    ((((𝟙 E : E ⟶ E)).app T).toFunctor.map k)

set_option backward.isDefEq.respectTransparency false in
private theorem nativeScalarOne_right_aux (T : LocallyDiscrete Cᵒᵖ) {e e' : (E).obj T}
    (k : e ⟶ e') :
    (ι ((ι X T.as.unop).op.toPseudofunctor.comp P) e.base).map
        ((L.scalarOne ((ι X T.as.unop).obj e.base)).inv.app e.fiber) ≫
      ((scalarSection true ≫ γ).app T).toFunctor.map k =
    Pseudofunctor.CoGrothendieck.Hom.mk
      (F := ((ι X T.as.unop).op.toPseudofunctor.comp P)) (X := e)
      (Y := (ι ((ι X T.as.unop).op.toPseudofunctor.comp P) e'.base).obj
        ((L.scalar ((ι X T.as.unop).obj e'.base) 1).obj e'.fiber)) k.base
      ((L.scalarOne ((ι X T.as.unop).obj e.base)).inv.app e.fiber ≫
        (((L.scalar ((ι X T.as.unop).obj e.base) (if true then 1 else 0)).map k.fiber ≫
          eqToHom (congrArg
            (fun s => (L.scalar ((ι X T.as.unop).obj e.base) s).obj
              ((P.map ((ι X T.as.unop).map k.base).op.toLoc).toFunctor.obj e'.fiber))
            (map_one (((Pseudofunctor.CoGrothendieck.forget X).op ⋙ R).map ((ι X T.as.unop).map k.base).op).hom).symm)) ≫
          (L.scalarRestriction ((ι X T.as.unop).map k.base) (if true then 1 else 0)).inv.app
            e'.fiber)) := by
  have m := nativeScalarSectionAction_map L true T k
    (map_one (((Pseudofunctor.CoGrothendieck.forget X).op ⋙ R).map ((ι X T.as.unop).map k.base).op).hom).symm
  have right := Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_map_comp_eq
    (F := ((ι X T.as.unop).op.toPseudofunctor.comp P)) (a := e.base)
    ((L.scalarOne ((ι X T.as.unop).obj e.base)).inv.app e.fiber)
    (((scalarSection true ≫ γ).app T).toFunctor.map k)
  erw [m] at right
  exact right

set_option backward.isDefEq.respectTransparency false in
theorem nativeScalarOneComponent_natural :
    ∀ (T : LocallyDiscrete Cᵒᵖ) {e e' : (E).obj T} (k : e ⟶ e'),
      (((𝟙 E : E ⟶ E)).app T).toFunctor.map k ≫ (nativeScalarOneIsoApp L T e').hom =
        (nativeScalarOneIsoApp L T e).hom ≫ ((oneAction).app T).toFunctor.map k := by
  intro T e e' k
  rw [nativeScalarOneIsoApp_hom, nativeScalarOneIsoApp_hom]
  exact (nativeScalarOne_left_aux L T k).trans
    ((congrArg (Pseudofunctor.CoGrothendieck.Hom.mk
      (F := ((ι X T.as.unop).op.toPseudofunctor.comp P)) (X := e)
      (Y := (ι ((ι X T.as.unop).op.toPseudofunctor.comp P) e'.base).obj
        ((L.scalar ((ι X T.as.unop).obj e'.base) 1).obj e'.fiber)) k.base)
      (nativeScalarOne_fiber_aux L T k)).trans
      (nativeScalarOne_right_aux L T k).symm)

set_option backward.isDefEq.respectTransparency false in
theorem nativeScalarZeroComponent_natural :
    ∀ (T : LocallyDiscrete Cᵒᵖ) {e e' : (E).obj T} (k : e ⟶ e'),
      ((zeroAction).app T).toFunctor.map k ≫ (nativeScalarZeroIsoApp L T e').hom =
        (nativeScalarZeroIsoApp L T e).hom ≫ ((zeroProjection).app T).toFunctor.map k := by
  intro T e e' k
  let _ := L.monoidal
  let Q := (ι X T.as.unop).op.toPseudofunctor.comp P
  let f := (ι X T.as.unop).map k.base
  let A := ((zeroAction).app T).toFunctor
  let Z := ((scalarZeroSection L).app T).toFunctor
  have m := nativeScalarSectionAction_map L false T k
    (map_zero (((Pseudofunctor.CoGrothendieck.forget X).op ⋙ R).map f.op).hom).symm
  have left := Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.comp_ι_map_eq (F := Q) (b := e'.base)
    ((L.scalarZero ((ι X T.as.unop).obj e'.base)).hom.app e'.fiber) (A.map k)
  have right := Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_map_comp_eq (F := Q) (a := e.base)
    ((L.scalarZero ((ι X T.as.unop).obj e.base)).hom.app e.fiber) (Z.map k.base)
  rw [nativeScalarZeroIsoApp_hom, nativeScalarZeroIsoApp_hom]
  refine left.trans (Eq.trans ?_ right.symm)
  erw [m, scalarZeroSection_map L T k.base]
  exact congrArg (Pseudofunctor.CoGrothendieck.Hom.mk (F := Q) (X := A.obj e)
    (Y := Z.obj e'.base) k.base) (L.scalarZero_fiber_naturality f (q := e'.fiber) k.fiber)

set_option backward.isDefEq.respectTransparency false in
private theorem nativeScalarMul_jdom_fst_aux (T : LocallyDiscrete Cᵒᵖ) {a : (D₂).obj T} :
    (((scalarIterate γ).app T).toFunctor.obj a).fst.1.as = a.fst.1.as :=
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem nativeScalarMul_jdom_snd_base_aux (T : LocallyDiscrete Cᵒᵖ) {a : (D₂).obj T} :
    (((scalarIterate γ).app T).toFunctor.obj a).snd.base = a.snd.snd.base :=
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem nativeScalarMul_j_snd_base_aux (T : LocallyDiscrete Cᵒᵖ) {a a' : (D₂).obj T}
    (k : a ⟶ a') :
    (((scalarIterate γ).app T).toFunctor.map k).snd.base = k.snd.snd.base :=
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem nativeScalarMul_hs_aux (T : LocallyDiscrete Cᵒᵖ) {a a' : (D₂).obj T}
    (k : a ⟶ a') :
    a.fst.1.as = ((Pseudofunctor.CoGrothendieck.forget X).op ⋙ R).map
        (((ι X T.as.unop).map k.snd.snd.base)).op a'.fst.1.as := by
  rw [Discrete.eq_of_hom k.fst.1]; simp
  exact (CategoryTheory.Functor.map_id_apply R T.as a'.fst.1.as).symm

set_option backward.isDefEq.respectTransparency false in
private theorem nativeScalarMul_ht_aux (T : LocallyDiscrete Cᵒᵖ) {a a' : (D₂).obj T}
    (k : a ⟶ a') :
    a.snd.fst.1.as = ((Pseudofunctor.CoGrothendieck.forget X).op ⋙ R).map
        (((ι X T.as.unop).map k.snd.snd.base)).op a'.snd.fst.1.as := by
  rw [Discrete.eq_of_hom k.snd.fst.1]; simp
  exact (CategoryTheory.Functor.map_id_apply R T.as a'.snd.fst.1.as).symm

set_option backward.isDefEq.respectTransparency false in
private theorem nativeScalarMul_hprod_aux (T : LocallyDiscrete Cᵒᵖ) {a a' : (D₂).obj T}
    (k : a ⟶ a') :
    a.fst.1.as * a.snd.fst.1.as = ((Pseudofunctor.CoGrothendieck.forget X).op ⋙ R).map
        (((ι X T.as.unop).map k.snd.snd.base)).op (a'.fst.1.as * a'.snd.fst.1.as) :=
  (congrArg₂ (· * ·) (nativeScalarMul_hs_aux T k) (nativeScalarMul_ht_aux T k)).trans
    (map_mul (((Pseudofunctor.CoGrothendieck.forget X).op ⋙ R).map (((ι X T.as.unop).map k.snd.snd.base)).op).hom
      a'.fst.1.as a'.snd.fst.1.as).symm

set_option backward.isDefEq.respectTransparency false in
private theorem nativeScalarMul_product_fiber_aux (T : LocallyDiscrete Cᵒᵖ) {a a' : (D₂).obj T}
    (k : a ⟶ a') :
    (((productAction).app T).toFunctor.map k).fiber =
      (((L.scalar ((ι X T.as.unop).obj a.snd.snd.base) (a.fst.1.as * a.snd.fst.1.as)).map
          k.snd.snd.fiber ≫
        eqToHom (congrArg
          (fun s => (L.scalar ((ι X T.as.unop).obj a.snd.snd.base) s).obj
            ((P.map ((ι X T.as.unop).map k.snd.snd.base).op.toLoc).toFunctor.obj
              a'.snd.snd.fiber))
          (nativeScalarMul_hprod_aux T k)))) ≫
        (L.scalarRestriction ((ι X T.as.unop).map k.snd.snd.base)
          (a'.fst.1.as * a'.snd.fst.1.as)).inv.app a'.snd.snd.fiber := by
  have hfib : ∀ {W W' : ((ι X T.as.unop).op.toPseudofunctor.comp P).CoGrothendieck}
      (m : W ⟶ W')
      {φ : W.fiber ⟶ ((((ι X T.as.unop).op.toPseudofunctor.comp P).map m.base.op.toLoc).toFunctor.obj
        W'.fiber)},
      m = Pseudofunctor.CoGrothendieck.Hom.mk m.base φ → m.fiber = φ := by
    intro W W' m φ h
    have h2 : Pseudofunctor.CoGrothendieck.Hom.mk m.base φ =
        Pseudofunctor.CoGrothendieck.Hom.mk m.base m.fiber := h.symm
    exact ((Pseudofunctor.CoGrothendieck.Hom.mk.injEq ..).mp h2 |>.2 |> eq_of_heq).symm
  exact hfib _ (nativeScalarMultiplyAction_map L T k (nativeScalarMul_hprod_aux T k))

set_option backward.isDefEq.respectTransparency false in
private theorem nativeScalarMul_left_aux (T : LocallyDiscrete Cᵒᵖ) {a a' : (D₂).obj T}
    (k : a ⟶ a') :
    ((productAction).app T).toFunctor.map k ≫ (nativeScalarMulIsoApp L T a').hom =
    Pseudofunctor.CoGrothendieck.Hom.mk
      (F := ((ι X T.as.unop).op.toPseudofunctor.comp P)) (X := ((productAction).app T).toFunctor.obj a) (Y := (ι ((ι X T.as.unop).op.toPseudofunctor.comp P) a'.snd.snd.base).obj ((L.scalar ((ι X T.as.unop).obj a'.snd.snd.base) a'.snd.fst.1.as ⋙ L.scalar ((ι X T.as.unop).obj a'.snd.snd.base) a'.fst.1.as).obj a'.snd.snd.fiber))
      (((productAction).app T).toFunctor.map k).base
      ((((productAction).app T).toFunctor.map k).fiber ≫
        (((ι X T.as.unop).op.toPseudofunctor.comp P).map (((productAction).app T).toFunctor.map k).base.op.toLoc).toFunctor.map ((L.scalarMul ((ι X T.as.unop).obj a'.snd.snd.base) a'.fst.1.as a'.snd.fst.1.as).hom.app a'.snd.snd.fiber)) := by
  have left := Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.comp_ι_map_eq
    (F := ((ι X T.as.unop).op.toPseudofunctor.comp P)) (b := a'.snd.snd.base)
    ((L.scalarMul ((ι X T.as.unop).obj a'.snd.snd.base) a'.fst.1.as a'.snd.fst.1.as).hom.app
      a'.snd.snd.fiber)
    (((productAction).app T).toFunctor.map k)
  rw [nativeScalarMulIsoApp_hom]
  convert left using 2

set_option backward.isDefEq.respectTransparency false in
private theorem nativeScalarMul_iterated_aux (T : LocallyDiscrete Cᵒᵖ) {a a' : (D₂).obj T}
    (k : a ⟶ a') :
    ((iteratedAction).app T).toFunctor.map k =
    Pseudofunctor.CoGrothendieck.Hom.mk
      (F := ((ι X T.as.unop).op.toPseudofunctor.comp P))
      (X := ((γ).app T).toFunctor.obj (((scalarIterate γ).app T).toFunctor.obj a))
      (Y := ((γ).app T).toFunctor.obj (((scalarIterate γ).app T).toFunctor.obj a'))
      (((scalarIterate γ).app T).toFunctor.map k).snd.base
      ((((L.scalar ((ι X T.as.unop).obj (((scalarIterate γ).app T).toFunctor.obj a).snd.base) (((scalarIterate γ).app T).toFunctor.obj a).fst.1.as).map
          (((scalarIterate γ).app T).toFunctor.map k).snd.fiber ≫
        eqToHom (congrArg
          (fun r => (L.scalar ((ι X T.as.unop).obj (((scalarIterate γ).app T).toFunctor.obj a).snd.base) r).obj
            ((P.map ((ι X T.as.unop).map (((scalarIterate γ).app T).toFunctor.map k).snd.base).op.toLoc).toFunctor.obj
              (((scalarIterate γ).app T).toFunctor.obj a').snd.fiber))
          (show (((scalarIterate γ).app T).toFunctor.obj a).fst.1.as = ((Pseudofunctor.CoGrothendieck.forget X).op ⋙ R).map
            ((ι X T.as.unop).map (((scalarIterate γ).app T).toFunctor.map k).snd.base).op
              (((scalarIterate γ).app T).toFunctor.obj a').fst.1.as by
          show a.fst.1.as = ((Pseudofunctor.CoGrothendieck.forget X).op ⋙ R).map
              ((ι X T.as.unop).map k.snd.snd.base).op a'.fst.1.as
          rw [Discrete.eq_of_hom k.fst.1]; simp
          exact (CategoryTheory.Functor.map_id_apply R T.as a'.fst.1.as).symm))) ≫
        (L.scalarRestriction ((ι X T.as.unop).map (((scalarIterate γ).app T).toFunctor.map k).snd.base)
          (((scalarIterate γ).app T).toFunctor.obj a').fst.1.as).inv.app (((scalarIterate γ).app T).toFunctor.obj a').snd.fiber)) := by
  simpa using nativeScalarAction_map L T (((scalarIterate γ).app T).toFunctor.map k) (show (((scalarIterate γ).app T).toFunctor.obj a).fst.1.as = ((Pseudofunctor.CoGrothendieck.forget X).op ⋙ R).map
            ((ι X T.as.unop).map (((scalarIterate γ).app T).toFunctor.map k).snd.base).op
              (((scalarIterate γ).app T).toFunctor.obj a').fst.1.as by
          show a.fst.1.as = ((Pseudofunctor.CoGrothendieck.forget X).op ⋙ R).map
              ((ι X T.as.unop).map k.snd.snd.base).op a'.fst.1.as
          rw [Discrete.eq_of_hom k.fst.1]; simp
          exact (CategoryTheory.Functor.map_id_apply R T.as a'.fst.1.as).symm)

set_option backward.isDefEq.respectTransparency false in
private theorem nativeScalarMul_snd_fiber_aux (T : LocallyDiscrete Cᵒᵖ) {a a' : (D₂).obj T}
    (k : a ⟶ a') :
    (((scalarIterate γ).app T).toFunctor.map k).snd.fiber =
      (((L.scalar ((ι X T.as.unop).obj a.snd.snd.base) a.snd.fst.1.as).map
          k.snd.snd.fiber ≫
        eqToHom (congrArg
          (fun r => (L.scalar ((ι X T.as.unop).obj a.snd.snd.base) r).obj
            ((P.map ((ι X T.as.unop).map k.snd.snd.base).op.toLoc).toFunctor.obj
              a'.snd.snd.fiber))
          (nativeScalarMul_ht_aux T k))) ≫
        (L.scalarRestriction ((ι X T.as.unop).map k.snd.snd.base)
          a'.snd.fst.1.as).inv.app a'.snd.snd.fiber) := by
  show (((γ).app T).toFunctor.map k.snd).fiber =
    (((L.scalar ((ι X T.as.unop).obj a.snd.snd.base) a.snd.fst.1.as).map
    k.snd.snd.fiber ≫
    eqToHom (congrArg
    (fun r => (L.scalar ((ι X T.as.unop).obj a.snd.snd.base) r).obj
    ((P.map ((ι X T.as.unop).map k.snd.snd.base).op.toLoc).toFunctor.obj
    a'.snd.snd.fiber))
    (nativeScalarMul_ht_aux T k))) ≫
    (L.scalarRestriction ((ι X T.as.unop).map k.snd.snd.base)
    a'.snd.fst.1.as).inv.app a'.snd.snd.fiber)
  have hi2 := nativeScalarAction_map L T k.snd (nativeScalarMul_ht_aux T k)
  simp only [hi2]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem nativeScalarMul_snd_obj_fiber_aux (T : LocallyDiscrete Cᵒᵖ) {a' : (D₂).obj T} :
    (((scalarIterate γ).app T).toFunctor.obj a').snd.fiber =
      ((L.scalar ((ι X T.as.unop).obj a'.snd.snd.base) a'.snd.fst.1.as).obj
        a'.snd.snd.fiber) :=
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem nativeScalarMul_iterated_fiber_eq (T : LocallyDiscrete Cᵒᵖ) {a a' : (D₂).obj T}
    (k : a ⟶ a') :
    (((L.scalar ((ι X T.as.unop).obj a.snd.snd.base) a.fst.1.as).map (((L.scalar ((ι X T.as.unop).obj a.snd.snd.base) a.snd.fst.1.as).map k.snd.snd.fiber ≫
            eqToHom (congrArg
              (fun r => (L.scalar ((ι X T.as.unop).obj a.snd.snd.base) r).obj
                ((P.map ((ι X T.as.unop).map k.snd.snd.base).op.toLoc).toFunctor.obj a'.snd.snd.fiber))
              (nativeScalarMul_ht_aux T k))) ≫
          (L.scalarRestriction ((ι X T.as.unop).map k.snd.snd.base) a'.snd.fst.1.as).inv.app a'.snd.snd.fiber) ≫
          eqToHom (congrArg
            (fun r => (L.scalar ((ι X T.as.unop).obj a.snd.snd.base) r).obj
              ((P.map ((ι X T.as.unop).map k.snd.snd.base).op.toLoc).toFunctor.obj
                ((L.scalar ((ι X T.as.unop).obj a'.snd.snd.base) a'.snd.fst.1.as).obj a'.snd.snd.fiber)))
            (nativeScalarMul_hs_aux T k))) ≫
        (L.scalarRestriction ((ι X T.as.unop).map k.snd.snd.base) a'.fst.1.as).inv.app
          ((L.scalar ((ι X T.as.unop).obj a'.snd.snd.base) a'.snd.fst.1.as).obj a'.snd.snd.fiber)) = (((iteratedAction).app T).toFunctor.map k).fiber := by
  have hfib : ∀ {W W' : ((ι X T.as.unop).op.toPseudofunctor.comp P).CoGrothendieck}
      (m : W ⟶ W')
      {φ : W.fiber ⟶ ((((ι X T.as.unop).op.toPseudofunctor.comp P).map m.base.op.toLoc).toFunctor.obj
        W'.fiber)},
      m = Pseudofunctor.CoGrothendieck.Hom.mk m.base φ → m.fiber = φ := by
    intro W W' m φ h
    have h2 : Pseudofunctor.CoGrothendieck.Hom.mk m.base φ =
        Pseudofunctor.CoGrothendieck.Hom.mk m.base m.fiber := h.symm
    exact ((Pseudofunctor.CoGrothendieck.Hom.mk.injEq ..).mp h2 |>.2 |> eq_of_heq).symm
  rw [hfib _ (nativeScalarMul_iterated_aux L T k)]
  simp only [nativeScalarMul_snd_fiber_aux, nativeScalarMul_jdom_fst_aux,
    nativeScalarMul_jdom_snd_base_aux, nativeScalarMul_j_snd_base_aux,
    nativeScalarMul_snd_obj_fiber_aux]

set_option backward.isDefEq.respectTransparency false in
private theorem nativeScalarMul_right_aux (T : LocallyDiscrete Cᵒᵖ) {a a' : (D₂).obj T}
    (k : a ⟶ a') :
    (nativeScalarMulIsoApp L T a).hom ≫ ((iteratedAction).app T).toFunctor.map k =
    Pseudofunctor.CoGrothendieck.Hom.mk
      (F := ((ι X T.as.unop).op.toPseudofunctor.comp P))
      (X := (ι ((ι X T.as.unop).op.toPseudofunctor.comp P) a.snd.snd.base).obj ((L.scalar ((ι X T.as.unop).obj a.snd.snd.base) (a.fst.1.as * a.snd.fst.1.as)).obj a.snd.snd.fiber))
      (Y := ((iteratedAction).app T).toFunctor.obj a')
      (((iteratedAction).app T).toFunctor.map k).base
      (((L.scalarMul ((ι X T.as.unop).obj a.snd.snd.base) a.fst.1.as a.snd.fst.1.as).hom.app a.snd.snd.fiber) ≫
        (((iteratedAction).app T).toFunctor.map k).fiber) := by
  have right := Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_map_comp_eq
    (F := ((ι X T.as.unop).op.toPseudofunctor.comp P)) (a := a.snd.snd.base)
    ((L.scalarMul ((ι X T.as.unop).obj a.snd.snd.base) a.fst.1.as a.snd.fst.1.as).hom.app
      a.snd.snd.fiber)
    (((iteratedAction).app T).toFunctor.map k)
  rw [nativeScalarMulIsoApp_hom]
  convert right using 2

set_option backward.isDefEq.respectTransparency false in
private theorem nativeScalarMul_hom_aux (T : LocallyDiscrete Cᵒᵖ) {a a' : (D₂).obj T}
    (k : a ⟶ a') :
    (nativeScalarMulIsoApp L T a).hom ≫ ((iteratedAction).app T).toFunctor.map k =
    Pseudofunctor.CoGrothendieck.Hom.mk
      (F := ((ι X T.as.unop).op.toPseudofunctor.comp P))
      (X := ((productAction).app T).toFunctor.obj a) (Y := (ι ((ι X T.as.unop).op.toPseudofunctor.comp P) a'.snd.snd.base).obj ((L.scalar ((ι X T.as.unop).obj a'.snd.snd.base) a'.snd.fst.1.as ⋙ L.scalar ((ι X T.as.unop).obj a'.snd.snd.base) a'.fst.1.as).obj a'.snd.snd.fiber))
      (((productAction).app T).toFunctor.map k).base
      (((L.scalarMul ((ι X T.as.unop).obj a.snd.snd.base) a.fst.1.as a.snd.fst.1.as).hom.app a.snd.snd.fiber) ≫
        (((iteratedAction).app T).toFunctor.map k).fiber) :=
  (nativeScalarMul_right_aux L T k).trans rfl

set_option backward.isDefEq.respectTransparency false in
private theorem nativeScalarMul_fiber_map_aux (T : LocallyDiscrete Cᵒᵖ) {a a' : (D₂).obj T}
    (k : a ⟶ a') :
    (((ι X T.as.unop).op.toPseudofunctor.comp P).map (((productAction).app T).toFunctor.map k).base.op.toLoc).toFunctor.map
        ((L.scalarMul ((ι X T.as.unop).obj a'.snd.snd.base) a'.fst.1.as a'.snd.fst.1.as).hom.app
          a'.snd.snd.fiber) =
      ((P.map ((ι X T.as.unop).map k.snd.snd.base).op.toLoc).toFunctor.map
        ((L.scalarMul ((ι X T.as.unop).obj a'.snd.snd.base) a'.fst.1.as a'.snd.fst.1.as).hom.app
          a'.snd.snd.fiber)) :=
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem nativeScalarMul_fiber_comp_product_aux (T : LocallyDiscrete Cᵒᵖ)
    {a a' : (D₂).obj T} (k : a ⟶ a') :
    (((productAction).app T).toFunctor.map k).fiber ≫
        (((ι X T.as.unop).op.toPseudofunctor.comp P).map (((productAction).app T).toFunctor.map k).base.op.toLoc).toFunctor.map
          ((L.scalarMul ((ι X T.as.unop).obj a'.snd.snd.base) a'.fst.1.as a'.snd.fst.1.as).hom.app
            a'.snd.snd.fiber) =
      ((((L.scalar ((ι X T.as.unop).obj a.snd.snd.base) (a.fst.1.as * a.snd.fst.1.as)).map
            k.snd.snd.fiber ≫
          eqToHom (congrArg
            (fun s => (L.scalar ((ι X T.as.unop).obj a.snd.snd.base) s).obj
              ((P.map ((ι X T.as.unop).map k.snd.snd.base).op.toLoc).toFunctor.obj
                a'.snd.snd.fiber))
            (nativeScalarMul_hprod_aux T k)))) ≫
          (L.scalarRestriction ((ι X T.as.unop).map k.snd.snd.base)
            (a'.fst.1.as * a'.snd.fst.1.as)).inv.app a'.snd.snd.fiber) ≫
        (((ι X T.as.unop).op.toPseudofunctor.comp P).map (((productAction).app T).toFunctor.map k).base.op.toLoc).toFunctor.map
          ((L.scalarMul ((ι X T.as.unop).obj a'.snd.snd.base) a'.fst.1.as a'.snd.fst.1.as).hom.app
            a'.snd.snd.fiber) :=
  congrArg (· ≫ (((ι X T.as.unop).op.toPseudofunctor.comp P).map (((productAction).app T).toFunctor.map k).base.op.toLoc).toFunctor.map
      ((L.scalarMul ((ι X T.as.unop).obj a'.snd.snd.base) a'.fst.1.as a'.snd.fst.1.as).hom.app
        a'.snd.snd.fiber)) (nativeScalarMul_product_fiber_aux L T k)

set_option backward.isDefEq.respectTransparency false in
private theorem nativeScalarMul_fiber_comp_map_aux (T : LocallyDiscrete Cᵒᵖ)
    {a a' : (D₂).obj T} (k : a ⟶ a') :
    ((((L.scalar ((ι X T.as.unop).obj a.snd.snd.base) (a.fst.1.as * a.snd.fst.1.as)).map
          k.snd.snd.fiber ≫
        eqToHom (congrArg
          (fun s => (L.scalar ((ι X T.as.unop).obj a.snd.snd.base) s).obj
            ((P.map ((ι X T.as.unop).map k.snd.snd.base).op.toLoc).toFunctor.obj
              a'.snd.snd.fiber))
          (nativeScalarMul_hprod_aux T k)))) ≫
        (L.scalarRestriction ((ι X T.as.unop).map k.snd.snd.base)
          (a'.fst.1.as * a'.snd.fst.1.as)).inv.app a'.snd.snd.fiber) ≫
      (((ι X T.as.unop).op.toPseudofunctor.comp P).map (((productAction).app T).toFunctor.map k).base.op.toLoc).toFunctor.map
        ((L.scalarMul ((ι X T.as.unop).obj a'.snd.snd.base) a'.fst.1.as a'.snd.fst.1.as).hom.app
          a'.snd.snd.fiber) =
    ((((L.scalar ((ι X T.as.unop).obj a.snd.snd.base) (a.fst.1.as * a.snd.fst.1.as)).map
          k.snd.snd.fiber ≫
        eqToHom (congrArg
          (fun s => (L.scalar ((ι X T.as.unop).obj a.snd.snd.base) s).obj
            ((P.map ((ι X T.as.unop).map k.snd.snd.base).op.toLoc).toFunctor.obj
              a'.snd.snd.fiber))
          (nativeScalarMul_hprod_aux T k)))) ≫
        (L.scalarRestriction ((ι X T.as.unop).map k.snd.snd.base)
          (a'.fst.1.as * a'.snd.fst.1.as)).inv.app a'.snd.snd.fiber) ≫
      ((P.map ((ι X T.as.unop).map k.snd.snd.base).op.toLoc).toFunctor.map
        ((L.scalarMul ((ι X T.as.unop).obj a'.snd.snd.base) a'.fst.1.as a'.snd.fst.1.as).hom.app
          a'.snd.snd.fiber)) :=
  congrArg (fun x => ((((L.scalar ((ι X T.as.unop).obj a.snd.snd.base) (a.fst.1.as * a.snd.fst.1.as)).map
          k.snd.snd.fiber ≫
        eqToHom (congrArg
          (fun s => (L.scalar ((ι X T.as.unop).obj a.snd.snd.base) s).obj
            ((P.map ((ι X T.as.unop).map k.snd.snd.base).op.toLoc).toFunctor.obj
              a'.snd.snd.fiber))
          (nativeScalarMul_hprod_aux T k)))) ≫
        (L.scalarRestriction ((ι X T.as.unop).map k.snd.snd.base)
          (a'.fst.1.as * a'.snd.fst.1.as)).inv.app a'.snd.snd.fiber) ≫ x)
    (nativeScalarMul_fiber_map_aux L T k)

set_option backward.isDefEq.respectTransparency false in
private theorem nativeScalarMul_fiber_nat_aux (T : LocallyDiscrete Cᵒᵖ)
    {a a' : (D₂).obj T} (k : a ⟶ a') :
    ((((L.scalar ((ι X T.as.unop).obj a.snd.snd.base) (a.fst.1.as * a.snd.fst.1.as)).map
          k.snd.snd.fiber ≫
        eqToHom (congrArg
          (fun s => (L.scalar ((ι X T.as.unop).obj a.snd.snd.base) s).obj
            ((P.map ((ι X T.as.unop).map k.snd.snd.base).op.toLoc).toFunctor.obj
              a'.snd.snd.fiber))
          (nativeScalarMul_hprod_aux T k)))) ≫
        (L.scalarRestriction ((ι X T.as.unop).map k.snd.snd.base)
          (a'.fst.1.as * a'.snd.fst.1.as)).inv.app a'.snd.snd.fiber) ≫
      ((P.map ((ι X T.as.unop).map k.snd.snd.base).op.toLoc).toFunctor.map
        ((L.scalarMul ((ι X T.as.unop).obj a'.snd.snd.base) a'.fst.1.as a'.snd.fst.1.as).hom.app
          a'.snd.snd.fiber)) =
    ((L.scalarMul ((ι X T.as.unop).obj a.snd.snd.base) a.fst.1.as a.snd.fst.1.as).hom.app
        a.snd.snd.fiber) ≫
      (((iteratedAction).app T).toFunctor.map k).fiber :=
  (L.scalarMul_fiber_naturality ((ι X T.as.unop).map k.snd.snd.base)
    (q := a'.snd.snd.fiber) k.snd.snd.fiber
    (nativeScalarMul_hs_aux T k) (nativeScalarMul_ht_aux T k)).trans
    (congrArg ((L.scalarMul ((ι X T.as.unop).obj a.snd.snd.base) a.fst.1.as
      a.snd.fst.1.as).hom.app a.snd.snd.fiber ≫ ·)
      (nativeScalarMul_iterated_fiber_eq L T k))

set_option backward.isDefEq.respectTransparency false in
private theorem nativeScalarMul_fiber_aux (T : LocallyDiscrete Cᵒᵖ) {a a' : (D₂).obj T}
    (k : a ⟶ a') :
    (((productAction).app T).toFunctor.map k).fiber ≫
      (((ι X T.as.unop).op.toPseudofunctor.comp P).map (((productAction).app T).toFunctor.map k).base.op.toLoc).toFunctor.map ((L.scalarMul ((ι X T.as.unop).obj a'.snd.snd.base) a'.fst.1.as a'.snd.fst.1.as).hom.app a'.snd.snd.fiber) =
    ((L.scalarMul ((ι X T.as.unop).obj a.snd.snd.base) a.fst.1.as a.snd.fst.1.as).hom.app a.snd.snd.fiber) ≫ (((iteratedAction).app T).toFunctor.map k).fiber := by
  exact (nativeScalarMul_fiber_comp_product_aux L T k).trans
    ((nativeScalarMul_fiber_comp_map_aux L T k).trans
      (nativeScalarMul_fiber_nat_aux L T k))

set_option backward.isDefEq.respectTransparency false in
theorem nativeScalarMulComponent_natural :
    ∀ (T : LocallyDiscrete Cᵒᵖ) {a a' : (D₂).obj T} (k : a ⟶ a'),
      ((productAction).app T).toFunctor.map k ≫ (nativeScalarMulIsoApp L T a').hom =
        (nativeScalarMulIsoApp L T a).hom ≫ ((iteratedAction).app T).toFunctor.map k := by
  intro T a a' k
  exact (nativeScalarMul_left_aux L T k).trans
    ((congrArg (Pseudofunctor.CoGrothendieck.Hom.mk
      (F := ((ι X T.as.unop).op.toPseudofunctor.comp P))
      (X := ((productAction).app T).toFunctor.obj a)
      (Y := (ι ((ι X T.as.unop).op.toPseudofunctor.comp P) a'.snd.snd.base).obj
        ((L.scalar ((ι X T.as.unop).obj a'.snd.snd.base) a'.fst.1.as).obj
          ((L.scalar ((ι X T.as.unop).obj a'.snd.snd.base) a'.snd.fst.1.as).obj
            a'.snd.snd.fiber))) (((productAction).app T).toFunctor.map k).base)
      (nativeScalarMul_fiber_aux L T k)).trans
      (nativeScalarMul_right_aux L T k).symm)


end HodgeAtoms.Stack
