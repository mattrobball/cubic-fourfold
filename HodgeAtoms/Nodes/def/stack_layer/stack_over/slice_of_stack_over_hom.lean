module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api.strong_transformation.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice.api
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.isoP.api
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.isoP_hom_fac
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.isoP_inv_fac
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.pullObj_mk
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.pull_map_inclFibre
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.g
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.g.api
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.mk
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.hom_ext
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.ext_of_cart
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pull
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pullObj_g
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pullIdApp_hom_val
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pullMap_fac
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pullComp_hom_app
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pullCompComponent
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pullCompComponent.api
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.g_eq_of_hom
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.cartesian_lift_comp_cartesian_lift
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.iota_map_comp_cg_hom
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.iso_p_hom_induced_pull_incl_map
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_groupoid
public import HodgeAtoms.Nodes.«def».stack_layer.total_cartesian_square
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
open HodgeAtoms.Nodes.def.stack_layer.slice_extension

universe u

set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{u}}

lemma eqToHom_symm_comp_self {C : Type*} [Category C] {a b : C} (h : a = b) :
    eqToHom h.symm ≫ eqToHom h = 𝟙 b := by
  cases h
  simp

lemma eqToHom_comp_symm_self {C : Type*} [Category C] {a b : C} (h : a = b) :
    eqToHom h ≫ eqToHom h.symm = 𝟙 a := by
  cases h
  simp

lemma conj_map_id_eq {C D : Type*} [Category C] [Category D] (G : C ⥤ D)
    {x : C} {y : D} (h : y = G.obj x) :
    eqToHom h ≫ G.map (𝟙 x) ≫ eqToHom h.symm = 𝟙 y := by
  rw [G.map_id, Category.id_comp]
  exact eqToHom_comp_symm_self h

lemma conj_map_comp_eq {C D : Type*} [Category C] [Category D] (G : C ⥤ D)
    {x₁ x₂ x₃ : C} (φ : x₁ ⟶ x₂) (ψ : x₂ ⟶ x₃)
    {y₁ y₂ y₃ : D} (h₁ : y₁ = G.obj x₁) (h₂ : y₂ = G.obj x₂) (h₃ : y₃ = G.obj x₃) :
    eqToHom h₁ ≫ G.map (φ ≫ ψ) ≫ eqToHom h₃.symm =
      (eqToHom h₁ ≫ G.map φ ≫ eqToHom h₂.symm) ≫
        (eqToHom h₂ ≫ G.map ψ ≫ eqToHom h₃.symm) := by
  rw [G.map_comp]
  have hcancel : eqToHom h₂.symm ≫ eqToHom h₂ = 𝟙 (G.obj x₂) :=
    eqToHom_symm_comp_self h₂
  have h1 : eqToHom h₁ ≫ (G.map φ ≫ G.map ψ) ≫ eqToHom h₃.symm =
      (eqToHom h₁ ≫ G.map φ) ≫ (G.map ψ ≫ eqToHom h₃.symm) := by
    rw [Category.assoc (G.map φ) (G.map ψ) (eqToHom h₃.symm)]
    rw [← Category.assoc (eqToHom h₁) (G.map φ) (G.map ψ ≫ eqToHom h₃.symm)]
  have h2 : (eqToHom h₁ ≫ G.map φ ≫ eqToHom h₂.symm) ≫
      (eqToHom h₂ ≫ G.map ψ ≫ eqToHom h₃.symm) =
      (eqToHom h₁ ≫ G.map φ) ≫ (G.map ψ ≫ eqToHom h₃.symm) := by
    rw [Category.assoc (eqToHom h₁) (G.map φ ≫ eqToHom h₂.symm)
      (eqToHom h₂ ≫ G.map ψ ≫ eqToHom h₃.symm)]
    rw [Category.assoc (G.map φ) (eqToHom h₂.symm)
      (eqToHom h₂ ≫ G.map ψ ≫ eqToHom h₃.symm)]
    rw [← Category.assoc (eqToHom h₂.symm) (eqToHom h₂)
      (G.map ψ ≫ eqToHom h₃.symm)]
    rw [hcancel, Category.id_comp]
    exact (Category.assoc (eqToHom h₁) (G.map φ) (G.map ψ ≫ eqToHom h₃.symm)).symm
  exact h1.trans h2.symm

lemma comp_mid_congr_ctx {C : Type*} [Category C] {W X Y Z T : C}
    (e : W ⟶ X) {a a' : X ⟶ Y} {b b' : Y ⟶ Z} (r : Z ⟶ T)
    (h : a ≫ b = a' ≫ b') :
    e ≫ a ≫ b ≫ r = e ≫ a' ≫ b' ≫ r := by
  calc
    e ≫ a ≫ b ≫ r = (e ≫ (a ≫ b)) ≫ r := by simp only [Category.assoc]
    _ = (e ≫ (a' ≫ b')) ≫ r := by rw [h]
    _ = e ≫ a' ≫ b' ≫ r := by simp only [Category.assoc]

lemma comp_mid2_congr_ctx {C : Type*} [Category C] {W X Y Z T U : C}
    (e₁ : W ⟶ X) (e₂ : X ⟶ Y) {a a' : Y ⟶ Z} {b b' : Z ⟶ T} (r : T ⟶ U)
    (h : a ≫ b = a' ≫ b') :
    e₁ ≫ e₂ ≫ a ≫ b ≫ r = e₁ ≫ e₂ ≫ a' ≫ b' ≫ r := by
  calc
    e₁ ≫ e₂ ≫ a ≫ b ≫ r = (e₁ ≫ e₂) ≫ a ≫ b ≫ r := by
      simp only [Category.assoc]
    _ = (e₁ ≫ e₂) ≫ a' ≫ b' ≫ r := by
      exact comp_mid_congr_ctx (e₁ ≫ e₂) r h
    _ = e₁ ≫ e₂ ≫ a' ≫ b' ≫ r := by
      simp only [Category.assoc]

noncomputable def conjFunctor {C D : Type*} [Category C] [Category D]
    (R : C ⥤ D) (o : C → D) (h : ∀ x, R.obj x = o x) : C ⥤ D where
  obj := o
  map {x y} φ := eqToHom (h x).symm ≫ R.map φ ≫ eqToHom (h y)
  map_id x := conj_map_id_eq R (h x).symm
  map_comp {x y z} φ ψ :=
    conj_map_comp_eq R φ ψ (h x).symm (h y).symm (h z).symm

lemma sliceMapNatApp_L_alg {C : Type*} [Category C]
    {W X Y₁ Y₂ Z S T U : C}
    (c₁ : W ⟶ X) (A : X ⟶ Y₁) (B : Y₁ ⟶ Z) (A' : X ⟶ Y₂) (B' : Y₂ ⟶ Z)
    (L₂ : Z ⟶ T) (L₁ : Y₂ ⟶ S) (C' : S ⟶ T) (r : T ⟶ U)
    (h1 : A ≫ B = A' ≫ B') (h2 : B' ≫ L₂ = L₁ ≫ C') :
    c₁ ≫ A ≫ B ≫ L₂ ≫ r = c₁ ≫ A' ≫ L₁ ≫ C' ≫ r := by
  calc
    c₁ ≫ A ≫ B ≫ L₂ ≫ r = (c₁ ≫ (A ≫ B)) ≫ L₂ ≫ r := by
      simp only [Category.assoc]
    _ = (c₁ ≫ (A' ≫ B')) ≫ L₂ ≫ r := by rw [h1]
    _ = c₁ ≫ A' ≫ (B' ≫ L₂) ≫ r := by
      simp only [Category.assoc]
    _ = c₁ ≫ A' ≫ (L₁ ≫ C') ≫ r := by rw [h2]
    _ = c₁ ≫ A' ≫ L₁ ≫ C' ≫ r := by
      simp only [Category.assoc]

noncomputable def sliceMapUnmk {Hv : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {U : Over S} (y : (totalProj Hv).Fiber U.left) (hg : SliceExtension.g y = U.hom) :
    Hv.obj ⟨op U⟩ :=
  show Hv.obj ⟨op (Over.mk U.hom)⟩ from
    hg ▸ ((SliceExtension.base_eq y).symm ▸ y.1.fiber)

lemma sliceMapMkUnmk {Hv : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {U : Over S} (y : (totalProj Hv).Fiber U.left) (hg : SliceExtension.g y = U.hom) :
    SliceExtension.mk U.hom (sliceMapUnmk y hg) = y :=
  SliceExtension.mk_eta' y hg

lemma sliceMapUnmkMk {Hv : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {U : Over S} (x : Hv.obj ⟨op U⟩) :
    sliceMapUnmk (SliceExtension.mk U.hom x) (SliceExtension.mk_g U.hom x) = x :=
  SliceExtension.mk_fiber_cast U.hom x

section SliceMap

variable {Fv Hv : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
  {hFG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (Fv.obj ⟨U⟩)}
  {hFS : Fv.IsStack (Scheme.fppfTopology.over S)}
  {hHG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (Hv.obj ⟨U⟩)}
  {hHS : Hv.IsStack (Scheme.fppfTopology.over S)}

variable (f : StackOver.Hom (StackOver.ofSlice Fv hFG hFS) (StackOver.ofSlice Hv hHG hHS))

noncomputable def sliceLeftFun (T : Scheme.{u}) :
    (totalProj Fv).Fiber T ⥤ (totalProj Hv).Fiber T :=
  (f.left.app ⟨op T⟩).toFunctor

noncomputable def sliceLeftNat {U V : Over S} (h : V ⟶ U) (a : (totalProj Fv).Fiber U.left) :
    letI : IsGroupoid ((totalProj Hv).Fiber V.left) := sliceExtension_isGroupoid hHG V.left
    (sliceLeftFun f V.left).obj ((SliceExtension.pull h.left).obj a) ≅
      (SliceExtension.pull h.left).obj ((sliceLeftFun f U.left).obj a) :=
  letI : IsGroupoid ((totalProj Hv).Fiber V.left) := sliceExtension_isGroupoid hHG V.left
  asIso ((f.left.naturality (h.left.op.toLoc)).hom.toNatTrans.app a)

lemma sliceMapStr_g (T : Scheme.{u}) (y : (totalProj Fv).Fiber T) :
    SliceExtension.g ((sliceLeftFun f T).obj y) = SliceExtension.g y :=
  StackOver.Hom.str_app f T y

noncomputable def sliceMapObj (U : Over S) (x : Fv.obj ⟨op U⟩) : Hv.obj ⟨op U⟩ :=
  sliceMapUnmk ((sliceLeftFun f U.left).obj ((inclFibre (F := Fv) U.left U.hom).obj x))
    (by rw [sliceMapStr_g f]; exact SliceExtension.mk_g U.hom x)

lemma sliceMapMkObj (U : Over S) (x : Fv.obj ⟨op U⟩) :
    (inclFibre (F := Hv) U.left U.hom).obj (sliceMapObj f U x) =
      (sliceLeftFun f U.left).obj ((inclFibre (F := Fv) U.left U.hom).obj x) :=
  sliceMapMkUnmk _ _

noncomputable def sliceMapMor (U : Over S) {x₁ x₂ : Fv.obj ⟨op U⟩} (φ : x₁ ⟶ x₂) :
    sliceMapObj f U x₁ ⟶ sliceMapObj f U x₂ :=
  (inclFibre (F := Hv) U.left U.hom).preimage
    (eqToHom (sliceMapMkObj f U x₁) ≫
      (sliceLeftFun f U.left).map ((inclFibre (F := Fv) U.left U.hom).map φ) ≫
      eqToHom (sliceMapMkObj f U x₂).symm)

lemma sliceMapMor_id (U : Over S) (x : Fv.obj ⟨op U⟩) :
    sliceMapMor f U (𝟙 x) = 𝟙 (sliceMapObj f U x) := by
  let J := inclFibre (F := Hv) U.left U.hom
  let I := inclFibre (F := Fv) U.left U.hom
  let G := sliceLeftFun f U.left
  apply J.map_injective
  have hpre : J.map (sliceMapMor f U (𝟙 x)) =
      eqToHom (sliceMapMkObj f U x) ≫
        G.map (I.map (𝟙 x)) ≫ eqToHom (sliceMapMkObj f U x).symm :=
    Functor.map_preimage J _
  have hmapid : I.map (𝟙 x) = 𝟙 (I.obj x) := I.map_id x
  have hconj : eqToHom (sliceMapMkObj f U x) ≫ G.map (I.map (𝟙 x)) ≫
      eqToHom (sliceMapMkObj f U x).symm = 𝟙 (J.obj (sliceMapObj f U x)) :=
    (congrArg (fun m => eqToHom (sliceMapMkObj f U x) ≫ G.map m ≫
        eqToHom (sliceMapMkObj f U x).symm) hmapid).trans
      (conj_map_id_eq G (sliceMapMkObj f U x))
  exact hpre.trans (hconj.trans (J.map_id (sliceMapObj f U x)).symm)

lemma sliceMapMor_comp (U : Over S) {x₁ x₂ x₃ : Fv.obj ⟨op U⟩}
    (φ : x₁ ⟶ x₂) (ψ : x₂ ⟶ x₃) :
    sliceMapMor f U (φ ≫ ψ) = sliceMapMor f U φ ≫ sliceMapMor f U ψ := by
  let J := inclFibre (F := Hv) U.left U.hom
  let I := inclFibre (F := Fv) U.left U.hom
  let G := sliceLeftFun f U.left
  have hpre : ∀ {a b : Fv.obj ⟨op U⟩} (χ : a ⟶ b),
      J.map (sliceMapMor f U χ) =
        eqToHom (sliceMapMkObj f U a) ≫
          G.map (I.map χ) ≫
          eqToHom (sliceMapMkObj f U b).symm :=
    fun χ => Functor.map_preimage J _
  have hconj := conj_map_comp_eq G (I.map φ) (I.map ψ)
    (sliceMapMkObj f U x₁) (sliceMapMkObj f U x₂) (sliceMapMkObj f U x₃)
  have hI : I.map (φ ≫ ψ) = I.map φ ≫ I.map ψ := I.map_comp φ ψ
  have hconj' : eqToHom (sliceMapMkObj f U x₁) ≫ G.map (I.map (φ ≫ ψ)) ≫
      eqToHom (sliceMapMkObj f U x₃).symm =
      (eqToHom (sliceMapMkObj f U x₁) ≫ G.map (I.map φ) ≫
          eqToHom (sliceMapMkObj f U x₂).symm) ≫
        (eqToHom (sliceMapMkObj f U x₂) ≫ G.map (I.map ψ) ≫
          eqToHom (sliceMapMkObj f U x₃).symm) :=
    (congrArg (fun m => eqToHom (sliceMapMkObj f U x₁) ≫ G.map m ≫
      eqToHom (sliceMapMkObj f U x₃).symm) hI).trans hconj
  have hJ : J.map (sliceMapMor f U (φ ≫ ψ)) =
      J.map (sliceMapMor f U φ ≫ sliceMapMor f U ψ) :=
    (hpre (φ ≫ ψ)).trans (hconj'.trans
      ((congrArg₂ (fun x y => x ≫ y) (hpre φ).symm (hpre ψ).symm).trans
        (J.map_comp _ _).symm))
  exact J.map_injective hJ

noncomputable abbrev sliceMapFun (U : Over S) : Fv.obj ⟨op U⟩ ⥤ Hv.obj ⟨op U⟩ :=
  { obj := sliceMapObj f U
    map := sliceMapMor f U
    map_id := sliceMapMor_id f U
    map_comp := sliceMapMor_comp f U }

@[simp] lemma sliceMapFun_obj (U : Over S) (x : Fv.obj ⟨op U⟩) :
    (sliceMapFun f U).obj x = sliceMapObj f U x := rfl

@[simp] lemma sliceMapFun_map (U : Over S) {x₁ x₂ : Fv.obj ⟨op U⟩} (φ : x₁ ⟶ x₂) :
    (sliceMapFun f U).map φ = sliceMapMor f U φ := rfl

noncomputable def sliceMapNatFibre {U V : Over S} (h : V ⟶ U) (x : Fv.obj ⟨op U⟩) :
    (inclFibre (F := Hv) V.left V.hom).obj
        ((sliceMapFun f V).obj ((Fv.map h.op.toLoc).toFunctor.obj x)) ≅
      (inclFibre (F := Hv) V.left V.hom).obj
        ((Hv.map h.op.toLoc).toFunctor.obj ((sliceMapFun f U).obj x)) := by
  let I_F := inclFibre (F := Fv) U.left U.hom
  let I_FV := inclFibre (F := Fv) V.left V.hom
  let I_H := inclFibre (F := Hv) U.left U.hom
  let I_HV := inclFibre (F := Hv) V.left V.hom
  let a : (totalProj Fv).Fiber U.left := I_F.obj x
  let e1 : I_HV.obj ((sliceMapFun f V).obj ((Fv.map h.op.toLoc).toFunctor.obj x)) ≅
      (sliceLeftFun f V.left).obj (I_FV.obj ((Fv.map h.op.toLoc).toFunctor.obj x)) :=
    eqToIso (sliceMapMkObj f V ((Fv.map h.op.toLoc).toFunctor.obj x))
  let e2 : (sliceLeftFun f V.left).obj (I_FV.obj ((Fv.map h.op.toLoc).toFunctor.obj x)) ≅
      (sliceLeftFun f V.left).obj ((SliceExtension.pull h.left).obj a) :=
    (sliceLeftFun f V.left).mapIso (HodgeAtoms.Stack.isoP (F := Fv) h x)
  let e3 : (sliceLeftFun f V.left).obj ((SliceExtension.pull h.left).obj a) ≅
      (SliceExtension.pull h.left).obj ((sliceLeftFun f U.left).obj a) :=
    sliceLeftNat f h a
  let e4 : (SliceExtension.pull h.left).obj ((sliceLeftFun f U.left).obj a) ≅
      (SliceExtension.pull h.left).obj (I_H.obj ((sliceMapFun f U).obj x)) :=
    (SliceExtension.pull h.left).mapIso (eqToIso (sliceMapMkObj f U x).symm)
  let e5 : (SliceExtension.pull h.left).obj (I_H.obj ((sliceMapFun f U).obj x)) ≅
      I_HV.obj ((Hv.map h.op.toLoc).toFunctor.obj ((sliceMapFun f U).obj x)) :=
    (HodgeAtoms.Stack.isoP (F := Hv) h ((sliceMapFun f U).obj x)).symm
  exact e1 ≪≫ e2 ≪≫ e3 ≪≫ e4 ≪≫ e5

noncomputable def sliceMapNatApp {U V : Over S} (h : V ⟶ U) (x : Fv.obj ⟨op U⟩) :
    (sliceMapFun f V).obj ((Fv.map h.op.toLoc).toFunctor.obj x) ≅
      (Hv.map h.op.toLoc).toFunctor.obj ((sliceMapFun f U).obj x) :=
  (inclFibre (F := Hv) V.left V.hom).preimageIso (sliceMapNatFibre f h x)

lemma sliceMapIsoP_naturality {U V : Over S} (h : V ⟶ U) {x₁ x₂ : Fv.obj ⟨op U⟩}
    (φ : x₁ ⟶ x₂) :
    (HodgeAtoms.Stack.isoP (F := Fv) h x₁).hom ≫
        (SliceExtension.pull (F := Fv) h.left).map
          ((inclFibre (F := Fv) U.left U.hom).map φ) =
      (inclFibre (F := Fv) V.left V.hom).map
          ((Fv.map h.op.toLoc).toFunctor.map φ) ≫
        (HodgeAtoms.Stack.isoP (F := Fv) h x₂).hom := by
  simpa only using HodgeAtoms.Stack.isoP_hom_inducedPull_inclMap (F := Fv)
    (f₂ := (show V ⟶ Over.mk U.hom from h)) (u := φ)

lemma sliceMapIsoP_naturality_Hv {U V : Over S} (h : V ⟶ U)
    {y₁ y₂ : Hv.obj ⟨op U⟩} (u : y₁ ⟶ y₂) :
    (HodgeAtoms.Stack.isoP (F := Hv) h y₁).hom ≫
        (SliceExtension.pull (F := Hv) h.left).map
          ((inclFibre (F := Hv) U.left U.hom).map u) =
      (inclFibre (F := Hv) V.left V.hom).map
          ((Hv.map h.op.toLoc).toFunctor.map u) ≫
        (HodgeAtoms.Stack.isoP (F := Hv) h y₂).hom := by
  simpa only using HodgeAtoms.Stack.isoP_hom_inducedPull_inclMap (F := Hv)
    (f₂ := (show V ⟶ Over.mk U.hom from h)) (u := u)

lemma sliceLeftNat_naturality {U V : Over S} (h : V ⟶ U)
    {a b : (totalProj Fv).Fiber U.left} (u : a ⟶ b) :
    (sliceLeftFun f V.left).map
        ((SliceExtension.pull (F := Fv) h.left).map u) ≫
        (sliceLeftNat f h b).hom =
      (sliceLeftNat f h a).hom ≫
        (SliceExtension.pull (F := Hv) h.left).map
          ((sliceLeftFun f U.left).map u) :=
  ((f.left.naturality (h.left.op.toLoc)).hom.toNatTrans).naturality u

lemma sliceMapNatFibre_hom {U V : Over S} (h : V ⟶ U) (x : Fv.obj ⟨op U⟩) :
    (sliceMapNatFibre f h x).hom =
      eqToHom (sliceMapMkObj f V ((Fv.map h.op.toLoc).toFunctor.obj x)) ≫
        (sliceLeftFun f V.left).map
          (HodgeAtoms.Stack.isoP (F := Fv) h x).hom ≫
        (sliceLeftNat f h ((inclFibre (F := Fv) U.left U.hom).obj x)).hom ≫
        (SliceExtension.pull (F := Hv) h.left).map
          (eqToHom (sliceMapMkObj f U x).symm) ≫
        (HodgeAtoms.Stack.isoP (F := Hv) h ((sliceMapFun f U).obj x)).inv := by
  simp only [sliceMapNatFibre, sliceMapFun_obj, Iso.trans_hom, Functor.mapIso_hom,
    eqToIso.hom, Iso.symm_hom]

lemma sliceMapNatApp_naturality_L {U V : Over S} (h : V ⟶ U)
    {x₁ x₂ : Fv.obj ⟨op U⟩} (φ : x₁ ⟶ x₂) :
      (inclFibre (F := Hv) V.left V.hom).map ((sliceMapFun f V).map ((Fv.map h.op.toLoc).toFunctor.map φ) ≫
        (sliceMapNatApp f h x₂).hom) =
      eqToHom (sliceMapMkObj f V ((Fv.map h.op.toLoc).toFunctor.obj x₁)) ≫
        (sliceLeftFun f V.left).map (HodgeAtoms.Stack.isoP (F := Fv) h x₁).hom ≫
        (sliceLeftNat f h ((inclFibre (F := Fv) U.left U.hom).obj x₁)).hom ≫
        (SliceExtension.pull (F := Hv) h.left).map
          ((sliceLeftFun f U.left).map ((inclFibre (F := Fv) U.left U.hom).map φ)) ≫
        (SliceExtension.pull (F := Hv) h.left).map
          (eqToHom (sliceMapMkObj f U x₂).symm) ≫
        (HodgeAtoms.Stack.isoP (F := Hv) h ((sliceMapFun f U).obj x₂)).inv := by
  have hNat : ∀ x,  (inclFibre (F := Hv) V.left V.hom).map (sliceMapNatApp f h x).hom = (sliceMapNatFibre f h x).hom :=
    fun x => Functor.map_preimage  (inclFibre (F := Hv) V.left V.hom) _
  have hpreV :  (inclFibre (F := Hv) V.left V.hom).map (sliceMapMor f V ((Fv.map h.op.toLoc).toFunctor.map φ)) =
      eqToHom (sliceMapMkObj f V ((Fv.map h.op.toLoc).toFunctor.obj x₁)) ≫
         (sliceLeftFun f V.left).map ( (inclFibre (F := Fv) V.left V.hom).map ((Fv.map h.op.toLoc).toFunctor.map φ)) ≫
        eqToHom (sliceMapMkObj f V ((Fv.map h.op.toLoc).toFunctor.obj x₂)).symm :=
    Functor.map_preimage  (inclFibre (F := Hv) V.left V.hom) _
  have hFvIso :  (inclFibre (F := Fv) V.left V.hom).map ((Fv.map h.op.toLoc).toFunctor.map φ) ≫  (HodgeAtoms.Stack.isoP (F := Fv) h x₂).hom =
       (HodgeAtoms.Stack.isoP (F := Fv) h x₁).hom ≫  (SliceExtension.pull (F := Fv) h.left).map ( (inclFibre (F := Fv) U.left U.hom).map φ) :=
    (sliceMapIsoP_naturality (Fv := Fv) h φ).symm
  have hGVIso :  (sliceLeftFun f V.left).map ( (inclFibre (F := Fv) V.left V.hom).map ((Fv.map h.op.toLoc).toFunctor.map φ)) ≫  (sliceLeftFun f V.left).map  (HodgeAtoms.Stack.isoP (F := Fv) h x₂).hom =
       (sliceLeftFun f V.left).map  (HodgeAtoms.Stack.isoP (F := Fv) h x₁).hom ≫  (sliceLeftFun f V.left).map ( (SliceExtension.pull (F := Fv) h.left).map ( (inclFibre (F := Fv) U.left U.hom).map φ)) := by
    rw [← Functor.map_comp, ← Functor.map_comp, hFvIso]
  have hLeftNat :  (sliceLeftFun f V.left).map ( (SliceExtension.pull (F := Fv) h.left).map ( (inclFibre (F := Fv) U.left U.hom).map φ)) ≫ (sliceLeftNat f h ( (inclFibre (F := Fv) U.left U.hom).obj x₂)).hom =
      (sliceLeftNat f h ( (inclFibre (F := Fv) U.left U.hom).obj x₁)).hom ≫  (SliceExtension.pull (F := Hv) h.left).map ( (sliceLeftFun f U.left).map ( (inclFibre (F := Fv) U.left U.hom).map φ)) :=
    sliceLeftNat_naturality f h ( (inclFibre (F := Fv) U.left U.hom).map φ)
  have hcancel : ∀ {X Y Z : (totalProj Hv).Fiber V.left} (e : X = Y) (r : Y ⟶ Z),
      eqToHom e.symm ≫ eqToHom e ≫ r = r := by
    intro X Y Z e r
    rw [← Category.assoc, eqToHom_symm_comp_self e, Category.id_comp]
  have mid : ∀ {W X Y₁ Y₂ Z T : (totalProj Hv).Fiber V.left}
      (e : W ⟶ X) (a : X ⟶ Y₁) (b : Y₁ ⟶ Z) (a' : X ⟶ Y₂) (b' : Y₂ ⟶ Z)
      (r : Z ⟶ T), a ≫ b = a' ≫ b' →
      e ≫ a ≫ b ≫ r = e ≫ a' ≫ b' ≫ r := by
    intro W X Y₁ Y₂ Z T e a b a' b' r h
    calc
      e ≫ a ≫ b ≫ r = (e ≫ (a ≫ b)) ≫ r := by simp only [Category.assoc]
      _ = (e ≫ (a' ≫ b')) ≫ r := by rw [h]
      _ = e ≫ a' ≫ b' ≫ r := by simp only [Category.assoc]
  rw [Functor.map_comp, hpreV, hNat x₂, sliceMapNatFibre_hom]
  simp only [Category.assoc]
  rw [hcancel (sliceMapMkObj f V ((Fv.map h.op.toLoc).toFunctor.obj x₂))
    ( (sliceLeftFun f V.left).map  (HodgeAtoms.Stack.isoP (F := Fv) h x₂).hom ≫ (sliceLeftNat f h ( (inclFibre (F := Fv) U.left U.hom).obj x₂)).hom ≫
       (SliceExtension.pull (F := Hv) h.left).map (eqToHom (sliceMapMkObj f U x₂).symm) ≫  (HodgeAtoms.Stack.isoP (F := Hv) h ((sliceMapFun f U).obj x₂)).inv)]
  exact sliceMapNatApp_L_alg
    (eqToHom (sliceMapMkObj f V ((Fv.map h.op.toLoc).toFunctor.obj x₁)))
    ( (sliceLeftFun f V.left).map ( (inclFibre (F := Fv) V.left V.hom).map ((Fv.map h.op.toLoc).toFunctor.map φ)))
    ( (sliceLeftFun f V.left).map  (HodgeAtoms.Stack.isoP (F := Fv) h x₂).hom)
    ( (sliceLeftFun f V.left).map  (HodgeAtoms.Stack.isoP (F := Fv) h x₁).hom)
    ( (sliceLeftFun f V.left).map ( (SliceExtension.pull (F := Fv) h.left).map ( (inclFibre (F := Fv) U.left U.hom).map φ)))
    (sliceLeftNat f h ( (inclFibre (F := Fv) U.left U.hom).obj x₂)).hom
    (sliceLeftNat f h ( (inclFibre (F := Fv) U.left U.hom).obj x₁)).hom
    ( (SliceExtension.pull (F := Hv) h.left).map ( (sliceLeftFun f U.left).map ( (inclFibre (F := Fv) U.left U.hom).map φ)))
    ( (SliceExtension.pull (F := Hv) h.left).map (eqToHom (sliceMapMkObj f U x₂).symm) ≫  (HodgeAtoms.Stack.isoP (F := Hv) h ((sliceMapFun f U).obj x₂)).inv)
    hGVIso hLeftNat
lemma sliceMapNatApp_naturality_R {U V : Over S} (h : V ⟶ U)
    {x₁ x₂ : Fv.obj ⟨op U⟩} (φ : x₁ ⟶ x₂) :
      (inclFibre (F := Hv) V.left V.hom).map ((sliceMapNatApp f h x₁).hom ≫
        (Hv.map h.op.toLoc).toFunctor.map ((sliceMapFun f U).map φ)) =
      eqToHom (sliceMapMkObj f V ((Fv.map h.op.toLoc).toFunctor.obj x₁)) ≫
        (sliceLeftFun f V.left).map (HodgeAtoms.Stack.isoP (F := Fv) h x₁).hom ≫
        (sliceLeftNat f h ((inclFibre (F := Fv) U.left U.hom).obj x₁)).hom ≫
        (SliceExtension.pull (F := Hv) h.left).map
          ((sliceLeftFun f U.left).map ((inclFibre (F := Fv) U.left U.hom).map φ)) ≫
        (SliceExtension.pull (F := Hv) h.left).map
          (eqToHom (sliceMapMkObj f U x₂).symm) ≫
        (HodgeAtoms.Stack.isoP (F := Hv) h ((sliceMapFun f U).obj x₂)).inv := by
  have hNat : ∀ x,  (inclFibre (F := Hv) V.left V.hom).map (sliceMapNatApp f h x).hom = (sliceMapNatFibre f h x).hom :=
    fun x => Functor.map_preimage  (inclFibre (F := Hv) V.left V.hom) _
  have hpreU :  (inclFibre (F := Hv) U.left U.hom).map (sliceMapMor f U φ) =
      eqToHom (sliceMapMkObj f U x₁) ≫
         (sliceLeftFun f U.left).map ( (inclFibre (F := Fv) U.left U.hom).map φ) ≫
        eqToHom (sliceMapMkObj f U x₂).symm :=
    Functor.map_preimage  (inclFibre (F := Hv) U.left U.hom) _
  have hHvIso :  (inclFibre (F := Hv) V.left V.hom).map ((Hv.map h.op.toLoc).toFunctor.map (sliceMapMor f U φ)) =
       (HodgeAtoms.Stack.isoP (F := Hv) h ((sliceMapFun f U).obj x₁)).hom ≫ ((SliceExtension.pull (F := Hv) h.left).map ( (inclFibre (F := Hv) U.left U.hom).map (sliceMapMor f U φ)) ≫  (HodgeAtoms.Stack.isoP (F := Hv) h ((sliceMapFun f U).obj x₂)).inv) := by
    have hh := sliceMapIsoP_naturality_Hv (Hv := Hv) h (sliceMapMor f U φ)
    calc
       (inclFibre (F := Hv) V.left V.hom).map ((Hv.map h.op.toLoc).toFunctor.map (sliceMapMor f U φ))
          =  (inclFibre (F := Hv) V.left V.hom).map ((Hv.map h.op.toLoc).toFunctor.map (sliceMapMor f U φ)) ≫ 𝟙 _ :=
              (Category.comp_id _).symm
      _ =  (inclFibre (F := Hv) V.left V.hom).map ((Hv.map h.op.toLoc).toFunctor.map (sliceMapMor f U φ)) ≫
            ( (HodgeAtoms.Stack.isoP (F := Hv) h ((sliceMapFun f U).obj x₂)).hom ≫  (HodgeAtoms.Stack.isoP (F := Hv) h ((sliceMapFun f U).obj x₂)).inv) := by rw [Iso.hom_inv_id]
      _ = ( (inclFibre (F := Hv) V.left V.hom).map ((Hv.map h.op.toLoc).toFunctor.map (sliceMapMor f U φ)) ≫  (HodgeAtoms.Stack.isoP (F := Hv) h ((sliceMapFun f U).obj x₂)).hom) ≫
             (HodgeAtoms.Stack.isoP (F := Hv) h ((sliceMapFun f U).obj x₂)).inv := (Category.assoc _ _ _).symm
      _ = ( (HodgeAtoms.Stack.isoP (F := Hv) h ((sliceMapFun f U).obj x₁)).hom ≫ (SliceExtension.pull (F := Hv) h.left).map ( (inclFibre (F := Hv) U.left U.hom).map (sliceMapMor f U φ))) ≫  (HodgeAtoms.Stack.isoP (F := Hv) h ((sliceMapFun f U).obj x₂)).inv := by rw [hh.symm]
      _ =  (HodgeAtoms.Stack.isoP (F := Hv) h ((sliceMapFun f U).obj x₁)).hom ≫ ((SliceExtension.pull (F := Hv) h.left).map ( (inclFibre (F := Hv) U.left U.hom).map (sliceMapMor f U φ)) ≫  (HodgeAtoms.Stack.isoP (F := Hv) h ((sliceMapFun f U).obj x₂)).inv) :=
            Category.assoc _ _ _
  have hmapcancel : ∀ {X Y : (totalProj Hv).Fiber U.left} {Z : (totalProj Hv).Fiber V.left}
      (e : X = Y) (r : (SliceExtension.pull (F := Hv) h.left).obj Y ⟶ Z),
      (SliceExtension.pull (F := Hv) h.left).map (eqToHom e.symm) ≫ (SliceExtension.pull (F := Hv) h.left).map (eqToHom e) ≫ r = r := by
    intro X Y Z e r
    rw [← Category.assoc, ← Functor.map_comp, eqToHom_symm_comp_self e]
    rw [show (SliceExtension.pull (F := Hv) h.left).map (𝟙 Y) = 𝟙 _ from (SliceExtension.pull (F := Hv) h.left).map_id Y, Category.id_comp]
  have hmapcancel2 : ∀ {X Y Z S : (totalProj Hv).Fiber U.left}
      {W : (totalProj Hv).Fiber V.left}
      (e : X = Y) (g : Y ⟶ Z) (e2 : Z = S)
      (r : (SliceExtension.pull (F := Hv) h.left).obj S ⟶ W),
      (SliceExtension.pull (F := Hv) h.left).map (eqToHom e.symm) ≫
        (SliceExtension.pull (F := Hv) h.left).map
          (eqToHom e ≫ g ≫ eqToHom e2) ≫ r =
      (SliceExtension.pull (F := Hv) h.left).map g ≫
        (SliceExtension.pull (F := Hv) h.left).map (eqToHom e2) ≫ r := by
    intro X Y Z S W e g e2 r
    let F := SliceExtension.pull (F := Hv) h.left
    calc
      F.map (eqToHom e.symm) ≫ F.map (eqToHom e ≫ g ≫ eqToHom e2) ≫ r
          = (F.map (eqToHom e.symm) ≫ F.map (eqToHom e ≫ g ≫ eqToHom e2)) ≫ r :=
              (Category.assoc _ _ _).symm
      _ = F.map (eqToHom e.symm ≫ (eqToHom e ≫ g ≫ eqToHom e2)) ≫ r := by
              rw [← Functor.map_comp]
      _ = F.map (g ≫ eqToHom e2) ≫ r := by
              congr 1
              rw [← Category.assoc (eqToHom e.symm) (eqToHom e) (g ≫ eqToHom e2),
                eqToHom_symm_comp_self e, Category.id_comp]
      _ = (F.map g ≫ F.map (eqToHom e2)) ≫ r := by rw [Functor.map_comp]
      _ = F.map g ≫ F.map (eqToHom e2) ≫ r := Category.assoc _ _ _
  rw [Functor.map_comp, hNat x₁, hHvIso, sliceMapNatFibre_hom]
  simp only [Category.assoc]
  rw [Iso.inv_hom_id_assoc
    (HodgeAtoms.Stack.isoP (F := Hv) h (sliceMapObj f U x₁))]
  rw [hpreU]
  erw [hmapcancel2 (sliceMapMkObj f U x₁)
    ((sliceLeftFun f U.left).map ((inclFibre (F := Fv) U.left U.hom).map φ))
    (sliceMapMkObj f U x₂).symm
    (HodgeAtoms.Stack.isoP (F := Hv) h ((sliceMapFun f U).obj x₂)).inv]

lemma sliceMapNatApp_naturality {U V : Over S} (h : V ⟶ U)
    {x₁ x₂ : Fv.obj ⟨op U⟩} (φ : x₁ ⟶ x₂) :
    (sliceMapFun f V).map ((Fv.map h.op.toLoc).toFunctor.map φ) ≫
        (sliceMapNatApp f h x₂).hom =
      (sliceMapNatApp f h x₁).hom ≫
        (Hv.map h.op.toLoc).toFunctor.map ((sliceMapFun f U).map φ) := by
  apply (inclFibre (F := Hv) V.left V.hom).map_injective
  rw [sliceMapNatApp_naturality_L f h φ, sliceMapNatApp_naturality_R f h φ]

noncomputable def sliceMapNatIso {U V : Over S} (h : V ⟶ U) :
    Fv.map h.op.toLoc ≫ (sliceMapFun f V).toCatHom ≅
      (sliceMapFun f U).toCatHom ≫ Hv.map h.op.toLoc :=
  Cat.Hom.isoMk (NatIso.ofComponents (fun x => sliceMapNatApp f h x)
    (fun {x₁ x₂} φ => sliceMapNatApp_naturality f h φ))

end SliceMap

end HodgeAtoms.Stack
