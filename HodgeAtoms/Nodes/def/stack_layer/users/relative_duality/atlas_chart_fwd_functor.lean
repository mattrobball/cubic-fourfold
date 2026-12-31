module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm

public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack

public section

open CategoryTheory Bicategory AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
private lemma fwdKey {X S : StackInGroupoids.{u}} (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    {V U Z D : Scheme.{u}} (g : (schemeStack V).toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (m : (schemeStack U).toSchPseudofunctor ⟶ (twoFibreProductStack p g).toSchPseudofunctor)
    (c : U ⟶ V) (v : Z ⟶ V) (a : D ⟶ U) (r : D ⟶ Z)
    (ha : IsPullback a r c v)
    (hm : m ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p g =
      ofPresheafHom (yoneda.map c))
    (A₀ : (schemeStack D).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (hA₀ : A₀ = ofPresheafHom (yoneda.map a) ≫
      (m ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p g))
    (e : (ofPresheafHom (yoneda.map a) ≫ ofPresheafHom (yoneda.map c)) ≅
      (ofPresheafHom (yoneda.map r) ≫ ofPresheafHom (yoneda.map v)))
    (he : e = Pseudofunctor.ofPresheafMapCompIsoOfEq
      ((yoneda.map_comp a c).symm.trans ((congrArg yoneda.map ha.w).trans
        (yoneda.map_comp r v))))
    (θ : A₀ ≫ p ≅ ofPresheafHom (yoneda.map r) ≫ ((ofPresheafHom (yoneda.map v)).vcomp g))
    (hθ : θ = (by
      let Fst := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p g
      let Snd := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p g
      let ofA : (schemeStack D).toSchPseudofunctor ⟶
          (schemeStack U).toSchPseudofunctor := ofPresheafHom (yoneda.map a)
      let ofC : (schemeStack U).toSchPseudofunctor ⟶
          (schemeStack V).toSchPseudofunctor := ofPresheafHom (yoneda.map c)
      let ofR : (schemeStack D).toSchPseudofunctor ⟶
          (schemeStack Z).toSchPseudofunctor := ofPresheafHom (yoneda.map r)
      let ofV : (schemeStack Z).toSchPseudofunctor ⟶
          (schemeStack V).toSchPseudofunctor := ofPresheafHom (yoneda.map v)
      calc A₀ ≫ p
          ≅ (ofA ≫ (m ≫ Fst)) ≫ p := eqToIso (congrArg (· ≫ p) hA₀)
        _ ≅ ofA ≫ ((m ≫ Fst) ≫ p) := α_ ofA (m ≫ Fst) p
        _ ≅ ofA ≫ (m ≫ (Fst ≫ p)) := whiskerLeftIso ofA (α_ m Fst p)
        _ ≅ ofA ≫ (m ≫ (Snd ≫ g)) :=
          whiskerLeftIso ofA (whiskerLeftIso m (twoFibreProductComm.{u, u + 1} p g))
        _ ≅ ofA ≫ ((m ≫ Snd) ≫ g) := whiskerLeftIso ofA (α_ m Snd g).symm
        _ ≅ ofA ≫ (ofC ≫ g) := whiskerLeftIso ofA (whiskerRightIso (eqToIso hm) g)
        _ ≅ (ofA ≫ ofC) ≫ g := (α_ ofA ofC g).symm
        _ ≅ (ofR ≫ ofV) ≫ g := whiskerRightIso e g
        _ ≅ ofR ≫ (ofV ≫ g) := α_ ofR ofV g))
    {W : Scheme.{u}}
    (tZ : (schemeStack W).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p ((ofPresheafHom (yoneda.map v)).vcomp g))
    (htVcell :
      let ofV : (schemeStack Z).toSchPseudofunctor ⟶
          (schemeStack V).toSchPseudofunctor := ofPresheafHom (yoneda.map v)
      let sZ := ofV.vcomp g
      let fstZ := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p sZ
      let sndZ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p sZ
      (tZ ≫ fstZ) ≫ p ≅ ((tZ ≫ sndZ) ≫ ofV) ≫ g)
    (hhtVcell : htVcell = (by
      let ofV : (schemeStack Z).toSchPseudofunctor ⟶
          (schemeStack V).toSchPseudofunctor := ofPresheafHom (yoneda.map v)
      let sZ := ofV.vcomp g
      let fstZ := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p sZ
      let sndZ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p sZ
      exact (α_ tZ fstZ p) ≪≫
        whiskerLeftIso tZ (twoFibreProductComm.{u, u + 1} p sZ) ≪≫
        whiskerLeftIso tZ (α_ sndZ ofV g).symm ≪≫
        (α_ tZ (sndZ ≫ ofV) g).symm ≪≫
        whiskerRightIso (α_ tZ sndZ ofV).symm g)) :
    ∀ (b : Scheme.{u}ᵒᵖ) (d : (schemeStack D).toSchPseudofunctor.obj ⟨b⟩)
      (w : (schemeStack W).toSchPseudofunctor.obj ⟨b⟩)
      (φx : (A₀.app ⟨b⟩).toFunctor.obj d ≅ ((tZ.app ⟨b⟩).toFunctor.obj w).fst)
      (φz : ((ofPresheafHom (yoneda.map r)).app ⟨b⟩).toFunctor.obj d ⟶ ((tZ.app ⟨b⟩).toFunctor.obj w).snd)
      (φv : ((ofPresheafHom (yoneda.map c)).app ⟨b⟩).toFunctor.obj (((ofPresheafHom (yoneda.map a)).app ⟨b⟩).toFunctor.obj d) ⟶
        ((ofPresheafHom (yoneda.map v)).app ⟨b⟩).toFunctor.obj ((tZ.app ⟨b⟩).toFunctor.obj w).snd),
      ((p.app ⟨b⟩).toFunctor.map φx.hom ≫ ((tZ.app ⟨b⟩).toFunctor.obj w).iso.hom =
        (θ.hom.as.app ⟨b⟩).toNatTrans.app d ≫ (((ofPresheafHom (yoneda.map v)).vcomp g).app ⟨b⟩).toFunctor.map φz) ↔
      ((p.app ⟨b⟩).toFunctor.map φx.hom ≫ ((((twoFibreProductLift.{u, u + 1} p g (tZ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p ((ofPresheafHom (yoneda.map v)).vcomp g)) ((tZ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p ((ofPresheafHom (yoneda.map v)).vcomp g)) ≫ ofPresheafHom (yoneda.map v)) htVcell)).app ⟨b⟩).toFunctor.obj w).iso.hom =
        eqToHom (congrArg ((p.app ⟨b⟩).toFunctor.obj) (congrArg (fun F => ((F.app ⟨b⟩).toFunctor.obj d)) hA₀)) ≫
        ((m.app ⟨b⟩).toFunctor.obj (((ofPresheafHom (yoneda.map a)).app ⟨b⟩).toFunctor.obj d)).iso.hom ≫
        eqToHom (congrArg ((g.app ⟨b⟩).toFunctor.obj)
          (congrArg (fun F => ((F.app ⟨b⟩).toFunctor.obj (((ofPresheafHom (yoneda.map a)).app ⟨b⟩).toFunctor.obj d))) hm)) ≫
        (g.app ⟨b⟩).toFunctor.map φv) := by
  let ofV : (schemeStack Z).toSchPseudofunctor ⟶
      (schemeStack V).toSchPseudofunctor := ofPresheafHom (yoneda.map v)
  let sZ : (schemeStack Z).toSchPseudofunctor ⟶ S.toSchPseudofunctor := ofV.vcomp g
  let fstZ := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p sZ
  let sndZ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p sZ
  let tV : (schemeStack W).toSchPseudofunctor ⟶
      (twoFibreProductStack p g).toSchPseudofunctor :=
    twoFibreProductLift.{u, u + 1} p g (tZ ≫ fstZ) ((tZ ≫ sndZ) ≫ ofV) htVcell
  let ofA : (schemeStack D).toSchPseudofunctor ⟶
      (schemeStack U).toSchPseudofunctor := ofPresheafHom (yoneda.map a)
  let ofC : (schemeStack U).toSchPseudofunctor ⟶
      (schemeStack V).toSchPseudofunctor := ofPresheafHom (yoneda.map c)
  let ofR : (schemeStack D).toSchPseudofunctor ⟶
      (schemeStack Z).toSchPseudofunctor := ofPresheafHom (yoneda.map r)
  let fstV := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p g
  let sndV := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p g
  let LZ : (schemeStack D).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p sZ :=
    twoFibreProductLift.{u, u + 1} p sZ A₀ ofR θ
  have hAfst : ∀ (b : Scheme.{u}ᵒᵖ) (d : (schemeStack D).toSchPseudofunctor.obj ⟨b⟩),
      (A₀.app ⟨b⟩).toFunctor.obj d =
        ((m ≫ fstV).app ⟨b⟩).toFunctor.obj ((ofA.app ⟨b⟩).toFunctor.obj d) :=
    fun b d => congrArg (fun F => ((F.app ⟨b⟩).toFunctor.obj d)) hA₀
  have hAsnd : ∀ (b : Scheme.{u}ᵒᵖ) (u : (schemeStack U).toSchPseudofunctor.obj ⟨b⟩),
      ((m ≫ sndV).app ⟨b⟩).toFunctor.obj u = (ofC.app ⟨b⟩).toFunctor.obj u :=
    fun b u => congrArg (fun F => ((F.app ⟨b⟩).toFunctor.obj u)) hm
  have hcomm : ∀ (b : Scheme.{u}ᵒᵖ)
      (x : (TauCeti.Stack.twoFiberProduct.{u + 1, u} p g).obj ⟨b⟩),
      ((twoFibreProductComm.{u, u + 1} p g).hom.as.app ⟨b⟩).toNatTrans.app x =
        x.iso.hom := fun b x => rfl
  have hθcomp : ∀ (b : Scheme.{u}ᵒᵖ) (d : (schemeStack D).toSchPseudofunctor.obj ⟨b⟩),
      (θ.hom.as.app ⟨b⟩).toNatTrans.app d =
        eqToHom (congrArg ((p.app ⟨b⟩).toFunctor.obj) (hAfst b d)) ≫
        ((m.app ⟨b⟩).toFunctor.obj ((ofA.app ⟨b⟩).toFunctor.obj d)).iso.hom ≫
        eqToHom (congrArg ((g.app ⟨b⟩).toFunctor.obj)
          (hAsnd b ((ofA.app ⟨b⟩).toFunctor.obj d))) ≫
        (g.app ⟨b⟩).toFunctor.map ((e.hom.as.app ⟨b⟩).toNatTrans.app d) := by
    intro b d
    rw [hθ]
    repeat erw [Iso.trans_hom]
    set_option backward.isDefEq.respectTransparency false in
    simp only [Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, Iso.symm_hom,
      Pseudofunctor.StrongTrans.homCategory_comp_as_app,
      Pseudofunctor.StrongTrans.whiskerLeft_as_app,
      Pseudofunctor.StrongTrans.whiskerRight_as_app,
      Pseudofunctor.StrongTrans.associator_hom_as_app,
      Pseudofunctor.StrongTrans.associator_inv_as_app,
      Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app]
    simp [hcomm, eqToHom_map]
    rfl
  have hcommZ : ∀ (b : Scheme.{u}ᵒᵖ)
      (x : (TauCeti.Stack.twoFiberProduct.{u + 1, u} p sZ).obj ⟨b⟩),
      ((twoFibreProductComm.{u, u + 1} p sZ).hom.as.app ⟨b⟩).toNatTrans.app x =
        x.iso.hom := fun b x => rfl
  have htVcomp : ∀ (b : Scheme.{u}ᵒᵖ) (w : (schemeStack W).toSchPseudofunctor.obj ⟨b⟩),
      ((tV.app ⟨b⟩).toFunctor.obj w).iso.hom =
        ((tZ.app ⟨b⟩).toFunctor.obj w).iso.hom := by
    intro b w
    change (htVcell.hom.as.app ⟨b⟩).toNatTrans.app w = _
    rw [hhtVcell]
    repeat erw [Iso.trans_hom]
    set_option backward.isDefEq.respectTransparency false in
    simp only [Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, Iso.symm_hom,
      Pseudofunctor.StrongTrans.homCategory_comp_as_app,
      Pseudofunctor.StrongTrans.whiskerLeft_as_app,
      Pseudofunctor.StrongTrans.whiskerRight_as_app,
      Pseudofunctor.StrongTrans.associator_hom_as_app,
      Pseudofunctor.StrongTrans.associator_inv_as_app,
      Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app]
    set_option backward.isDefEq.respectTransparency false in
    simp [hcommZ]
    exact Category.comp_id _
  have htVfst : ∀ (b : Scheme.{u}ᵒᵖ) (w : (schemeStack W).toSchPseudofunctor.obj ⟨b⟩),
      ((tV.app ⟨b⟩).toFunctor.obj w).fst = ((tZ.app ⟨b⟩).toFunctor.obj w).fst :=
    fun b w => rfl
  have htVsnd : ∀ (b : Scheme.{u}ᵒᵖ) (w : (schemeStack W).toSchPseudofunctor.obj ⟨b⟩),
      ((tV.app ⟨b⟩).toFunctor.obj w).snd =
        (ofV.app ⟨b⟩).toFunctor.obj ((tZ.app ⟨b⟩).toFunctor.obj w).snd :=
    fun b w => rfl
  have hsub : ∀ {T : Scheme.{u}} {b : Scheme.{u}ᵒᵖ}
      {x y : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩} (φ ψ : x ⟶ y), φ = ψ := by
    intro T b x y φ ψ
    rcases φ with ⟨φ⟩
    rcases ψ with ⟨ψ⟩
    rfl
  intro b d w φx φz φv
  have hsZmap : (((ofPresheafHom (yoneda.map v)).vcomp g).app ⟨b⟩).toFunctor.map φz =
      (g.app ⟨b⟩).toFunctor.map (((ofPresheafHom (yoneda.map v)).app ⟨b⟩).toFunctor.map φz) := rfl
  have hφv : (e.hom.as.app ⟨b⟩).toNatTrans.app d ≫
      ((ofPresheafHom (yoneda.map v)).app ⟨b⟩).toFunctor.map φz = φv := hsub _ _
  erw [htVcomp b w]
  constructor <;> intro h
  · rw [hθcomp b d] at h
    set_option backward.isDefEq.respectTransparency false in
    rw [h]
    set_option backward.isDefEq.respectTransparency false in
    simp only [Category.assoc, hsZmap, ← Functor.map_comp, hφv]
    rfl
  · set_option backward.isDefEq.respectTransparency false in
    rw [hθcomp b d, h]
    set_option backward.isDefEq.respectTransparency false in
    simp only [Category.assoc, hsZmap, ← Functor.map_comp, hφv]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- The forward comparison between test fibres for a pulled-back scheme chart. -/
@[blueprint "atlas_chart_fwd_functor"]
def atlasChartFwdFunctor
    {X S : StackInGroupoids.{u}} (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    {V U Z D : Scheme.{u}} (g : (schemeStack V).toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (m : (schemeStack U).toSchPseudofunctor ⟶ (twoFibreProductStack p g).toSchPseudofunctor)
    (c : U ⟶ V) (v : Z ⟶ V) (a : D ⟶ U) (r : D ⟶ Z)
    (ha : IsPullback a r c v)
    (hm : m ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p g =
      ofPresheafHom (yoneda.map c))
    (A₀ : (schemeStack D).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (hA₀ : A₀ = ofPresheafHom (yoneda.map a) ≫
      (m ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p g))
    (e : (ofPresheafHom (yoneda.map a) ≫ ofPresheafHom (yoneda.map c)) ≅
      (ofPresheafHom (yoneda.map r) ≫ ofPresheafHom (yoneda.map v)))
    (he : e = Pseudofunctor.ofPresheafMapCompIsoOfEq
      ((yoneda.map_comp a c).symm.trans ((congrArg yoneda.map ha.w).trans
        (yoneda.map_comp r v))))
    (θ : A₀ ≫ p ≅ ofPresheafHom (yoneda.map r) ≫ ((ofPresheafHom (yoneda.map v)).vcomp g))
    (hθ : θ = (by
      let Fst := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p g
      let Snd := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p g
      let ofA : (schemeStack D).toSchPseudofunctor ⟶
          (schemeStack U).toSchPseudofunctor := ofPresheafHom (yoneda.map a)
      let ofC : (schemeStack U).toSchPseudofunctor ⟶
          (schemeStack V).toSchPseudofunctor := ofPresheafHom (yoneda.map c)
      let ofR : (schemeStack D).toSchPseudofunctor ⟶
          (schemeStack Z).toSchPseudofunctor := ofPresheafHom (yoneda.map r)
      let ofV : (schemeStack Z).toSchPseudofunctor ⟶
          (schemeStack V).toSchPseudofunctor := ofPresheafHom (yoneda.map v)
      calc A₀ ≫ p
          ≅ (ofA ≫ (m ≫ Fst)) ≫ p := eqToIso (congrArg (· ≫ p) hA₀)
        _ ≅ ofA ≫ ((m ≫ Fst) ≫ p) := α_ ofA (m ≫ Fst) p
        _ ≅ ofA ≫ (m ≫ (Fst ≫ p)) := whiskerLeftIso ofA (α_ m Fst p)
        _ ≅ ofA ≫ (m ≫ (Snd ≫ g)) :=
          whiskerLeftIso ofA (whiskerLeftIso m (twoFibreProductComm.{u, u + 1} p g))
        _ ≅ ofA ≫ ((m ≫ Snd) ≫ g) := whiskerLeftIso ofA (α_ m Snd g).symm
        _ ≅ ofA ≫ (ofC ≫ g) := whiskerLeftIso ofA (whiskerRightIso (eqToIso hm) g)
        _ ≅ (ofA ≫ ofC) ≫ g := (α_ ofA ofC g).symm
        _ ≅ (ofR ≫ ofV) ≫ g := whiskerRightIso e g
        _ ≅ ofR ≫ (ofV ≫ g) := α_ ofR ofV g))
    {W : Scheme.{u}}
    (tZ : (schemeStack W).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p ((ofPresheafHom (yoneda.map v)).vcomp g))
    (htVcell :
      let ofV : (schemeStack Z).toSchPseudofunctor ⟶
          (schemeStack V).toSchPseudofunctor := ofPresheafHom (yoneda.map v)
      let sZ := ofV.vcomp g
      let fstZ := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p sZ
      let sndZ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p sZ
      (tZ ≫ fstZ) ≫ p ≅ ((tZ ≫ sndZ) ≫ ofV) ≫ g)
    (hhtVcell : htVcell = (by
      let ofV : (schemeStack Z).toSchPseudofunctor ⟶
          (schemeStack V).toSchPseudofunctor := ofPresheafHom (yoneda.map v)
      let sZ := ofV.vcomp g
      let fstZ := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p sZ
      let sndZ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p sZ
      exact (α_ tZ fstZ p) ≪≫
        whiskerLeftIso tZ (twoFibreProductComm.{u, u + 1} p sZ) ≪≫
        whiskerLeftIso tZ (α_ sndZ ofV g).symm ≪≫
        (α_ tZ (sndZ ≫ ofV) g).symm ≪≫
        whiskerRightIso (α_ tZ sndZ ofV).symm g))
    : ∀ b : Scheme.{u}ᵒᵖ,
      CategoricalPullback
        ((twoFibreProductLift.{u, u + 1} p ((ofPresheafHom (yoneda.map v)).vcomp g) A₀
          (ofPresheafHom (yoneda.map r)) θ).app ⟨b⟩).toFunctor
        ((tZ.app ⟨b⟩).toFunctor) ⥤
      CategoricalPullback ((m.app ⟨b⟩).toFunctor)
        (((twoFibreProductLift.{u, u + 1} p g (tZ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p ((ofPresheafHom (yoneda.map v)).vcomp g)) ((tZ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p ((ofPresheafHom (yoneda.map v)).vcomp g)) ≫ ofPresheafHom (yoneda.map v)) htVcell).app ⟨b⟩).toFunctor) :=
    fun b =>
    { obj := fun x =>
        ⟨((ofPresheafHom (yoneda.map a)).app ⟨b⟩).toFunctor.obj x.fst, x.snd,
          CategoricalPullback.mkIso
            (eqToIso (congrArg (fun F => ((F.app ⟨b⟩).toFunctor.obj x.fst)) hA₀).symm ≪≫ (CategoricalPullback.π₁ _ _).mapIso x.iso ≪≫
              eqToIso (show (((twoFibreProductLift.{u, u + 1} p g (tZ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p ((ofPresheafHom (yoneda.map v)).vcomp g)) ((tZ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p ((ofPresheafHom (yoneda.map v)).vcomp g)) ≫ ofPresheafHom (yoneda.map v)) htVcell).app ⟨b⟩).toFunctor.obj x.snd).fst = ((tZ.app ⟨b⟩).toFunctor.obj x.snd).fst from rfl).symm)
            (eqToIso (congrArg (fun F => ((F.app ⟨b⟩).toFunctor.obj ((ofPresheafHom (yoneda.map a)).app ⟨b⟩ |>.toFunctor.obj x.fst))) hm) ≪≫ (Pseudofunctor.ofPresheaf.isoMk (P := yoneda.obj V) (X := b) (by
              have hLZsnd : ∀ (b : Scheme.{u}ᵒᵖ) (d : (schemeStack D).toSchPseudofunctor.obj ⟨b⟩), (((twoFibreProductLift.{u, u + 1} p ((ofPresheafHom (yoneda.map v)).vcomp g) A₀ (ofPresheafHom (yoneda.map r)) θ).app ⟨b⟩).toFunctor.obj d).snd = (((ofPresheafHom (yoneda.map r)).app ⟨b⟩).toFunctor.obj d) := fun b d => rfl
              have hz := Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj Z) x.iso.hom.snd
              rw [hLZsnd b x.fst] at hz
              change Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Z) b (((ofPresheafHom (yoneda.map r)).app ⟨b⟩).toFunctor.obj x.fst) = _ at hz
              change Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) b (((ofPresheafHom (yoneda.map c)).app ⟨b⟩).toFunctor.obj (((ofPresheafHom (yoneda.map a)).app ⟨b⟩).toFunctor.obj x.fst)) = Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) b (((ofPresheafHom (yoneda.map v)).app ⟨b⟩).toFunctor.obj (((tZ.app ⟨b⟩).toFunctor.obj x.snd).snd))
              simp only [yoneda_map_app, TypeCat.ofHom_apply] at hz ⊢
              change (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj D) b x.fst) ≫ r = Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Z) b (((tZ.app ⟨b⟩).toFunctor.obj x.snd).snd) at hz
              change ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj D) b x.fst) ≫ a) ≫ c = Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Z) b (((tZ.app ⟨b⟩).toFunctor.obj x.snd).snd) ≫ v
              rw [Category.assoc (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj D) b x.fst) a c, ha.w, ← Category.assoc, hz])) ≪≫
              eqToIso (show (((twoFibreProductLift.{u, u + 1} p g (tZ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p ((ofPresheafHom (yoneda.map v)).vcomp g)) ((tZ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p ((ofPresheafHom (yoneda.map v)).vcomp g)) ≫ ofPresheafHom (yoneda.map v)) htVcell).app ⟨b⟩).toFunctor.obj x.snd).snd = ((ofPresheafHom (yoneda.map v) : (schemeStack Z).toSchPseudofunctor ⟶ (schemeStack V).toSchPseudofunctor).app ⟨b⟩).toFunctor.obj ((tZ.app ⟨b⟩).toFunctor.obj x.snd).snd from rfl).symm)
            (by
              let ofV : (schemeStack Z).toSchPseudofunctor ⟶ (schemeStack V).toSchPseudofunctor := ofPresheafHom (yoneda.map v)
              let sZ : (schemeStack Z).toSchPseudofunctor ⟶ S.toSchPseudofunctor := ofV.vcomp g
              let fstZ := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p sZ
              let sndZ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p sZ
              let tV : (schemeStack W).toSchPseudofunctor ⟶ (twoFibreProductStack p g).toSchPseudofunctor := twoFibreProductLift.{u, u + 1} p g (tZ ≫ fstZ) ((tZ ≫ sndZ) ≫ ofV) htVcell
              let ofA : (schemeStack D).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor := ofPresheafHom (yoneda.map a)
              let ofC : (schemeStack U).toSchPseudofunctor ⟶ (schemeStack V).toSchPseudofunctor := ofPresheafHom (yoneda.map c)
              let ofR : (schemeStack D).toSchPseudofunctor ⟶ (schemeStack Z).toSchPseudofunctor := ofPresheafHom (yoneda.map r)
              let fstV := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p g
              let sndV := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p g
              let LZ : (schemeStack D).toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} p sZ := twoFibreProductLift.{u, u + 1} p sZ A₀ ofR θ
              have hAfst : ∀ (b : Scheme.{u}ᵒᵖ) (d : (schemeStack D).toSchPseudofunctor.obj ⟨b⟩), (A₀.app ⟨b⟩).toFunctor.obj d = ((m ≫ fstV).app ⟨b⟩).toFunctor.obj ((ofA.app ⟨b⟩).toFunctor.obj d) := fun b d => congrArg (fun F => ((F.app ⟨b⟩).toFunctor.obj d)) hA₀
              have hAsnd : ∀ (b : Scheme.{u}ᵒᵖ) (u : (schemeStack U).toSchPseudofunctor.obj ⟨b⟩), ((m ≫ sndV).app ⟨b⟩).toFunctor.obj u = (ofC.app ⟨b⟩).toFunctor.obj u := fun b u => congrArg (fun F => ((F.app ⟨b⟩).toFunctor.obj u)) hm
              have htVfst : ∀ (b : Scheme.{u}ᵒᵖ) (w : (schemeStack W).toSchPseudofunctor.obj ⟨b⟩), ((tV.app ⟨b⟩).toFunctor.obj w).fst = ((tZ.app ⟨b⟩).toFunctor.obj w).fst := fun b w => rfl
              have htVsnd : ∀ (b : Scheme.{u}ᵒᵖ) (w : (schemeStack W).toSchPseudofunctor.obj ⟨b⟩), ((tV.app ⟨b⟩).toFunctor.obj w).snd = (ofV.app ⟨b⟩).toFunctor.obj ((tZ.app ⟨b⟩).toFunctor.obj w).snd := fun b w => rfl
              have hLZsnd : ∀ (b : Scheme.{u}ᵒᵖ) (d : (schemeStack D).toSchPseudofunctor.obj ⟨b⟩), (((twoFibreProductLift.{u, u + 1} p ((ofPresheafHom (yoneda.map v)).vcomp g) A₀ (ofPresheafHom (yoneda.map r)) θ).app ⟨b⟩).toFunctor.obj d).snd = ((ofR.app ⟨b⟩).toFunctor.obj d) := fun b d => rfl
              let hmid : ∀ (b : Scheme.{u}ᵒᵖ) (x : CategoricalPullback ((twoFibreProductLift.{u, u + 1} p ((ofPresheafHom (yoneda.map v)).vcomp g) A₀ (ofPresheafHom (yoneda.map r)) θ).app ⟨b⟩).toFunctor ((tZ.app ⟨b⟩).toFunctor)), (ofC.app ⟨b⟩).toFunctor.obj ((ofA.app ⟨b⟩).toFunctor.obj x.fst) ≅ (ofV.app ⟨b⟩).toFunctor.obj (((tZ.app ⟨b⟩).toFunctor.obj x.snd).snd) := fun b x => Pseudofunctor.ofPresheaf.isoMk (P := yoneda.obj V) (X := b) (by
                have hLZsnd : ∀ (b : Scheme.{u}ᵒᵖ) (d : (schemeStack D).toSchPseudofunctor.obj ⟨b⟩), (((twoFibreProductLift.{u, u + 1} p ((ofPresheafHom (yoneda.map v)).vcomp g) A₀ (ofPresheafHom (yoneda.map r)) θ).app ⟨b⟩).toFunctor.obj d).snd = (((ofPresheafHom (yoneda.map r)).app ⟨b⟩).toFunctor.obj d) := fun b d => rfl
                have hz := Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj Z) x.iso.hom.snd
                rw [hLZsnd b x.fst] at hz
                change Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Z) b (((ofPresheafHom (yoneda.map r)).app ⟨b⟩).toFunctor.obj x.fst) = _ at hz
                change Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) b (((ofPresheafHom (yoneda.map c)).app ⟨b⟩).toFunctor.obj (((ofPresheafHom (yoneda.map a)).app ⟨b⟩).toFunctor.obj x.fst)) = Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) b (((ofPresheafHom (yoneda.map v)).app ⟨b⟩).toFunctor.obj (((tZ.app ⟨b⟩).toFunctor.obj x.snd).snd))
                simp only [yoneda_map_app, TypeCat.ofHom_apply] at hz ⊢
                change (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj D) b x.fst) ≫ r = Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Z) b (((tZ.app ⟨b⟩).toFunctor.obj x.snd).snd) at hz
                change ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj D) b x.fst) ≫ a) ≫ c = Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Z) b (((tZ.app ⟨b⟩).toFunctor.obj x.snd).snd) ≫ v
                rw [Category.assoc (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj D) b x.fst) a c, ha.w, ← Category.assoc, hz])
              have key := fwdKey p g m c v a r ha hm A₀ hA₀ e he θ hθ tZ htVcell hhtVcell
              have hCZ : (p.app ⟨b⟩).toFunctor.map x.iso.hom.fst ≫ ((tZ.app ⟨b⟩).toFunctor.obj x.snd).iso.hom = (θ.hom.as.app ⟨b⟩).toNatTrans.app x.fst ≫ (sZ.app ⟨b⟩).toFunctor.map x.iso.hom.snd := x.iso.hom.w
              have hCV := (key b x.fst x.snd ((CategoricalPullback.π₁ _ _).mapIso x.iso) x.iso.hom.snd (hmid b x).hom).mp hCZ
              erw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.trans_hom]
              repeat erw [eqToIso.hom]
              have hmap1 : (p.app ⟨b⟩).toFunctor.map (eqToHom (hAfst b x.fst).symm) = eqToHom (congrArg ((p.app ⟨b⟩).toFunctor.obj) (hAfst b x.fst).symm) := eqToHom_map _ _
              have hmap2 : (g.app ⟨b⟩).toFunctor.map (eqToHom (hAsnd b ((ofA.app ⟨b⟩).toFunctor.obj x.fst))) = eqToHom (congrArg ((g.app ⟨b⟩).toFunctor.obj) (hAsnd b ((ofA.app ⟨b⟩).toFunctor.obj x.fst))) := eqToHom_map _ _
              have hmap3 : (p.app ⟨b⟩).toFunctor.map (eqToHom (htVfst b x.snd).symm) = 𝟙 _ := (eqToHom_map _ _).trans rfl
              have hmap4 : (g.app ⟨b⟩).toFunctor.map (eqToHom (htVsnd b x.snd).symm) = 𝟙 _ := (eqToHom_map _ _).trans rfl
              set_option backward.isDefEq.respectTransparency false in
              calc (p.app ⟨b⟩).toFunctor.map (eqToHom (hAfst b x.fst).symm ≫ (((CategoricalPullback.π₁ _ _).mapIso x.iso).hom ≫ eqToHom (htVfst b x.snd).symm)) ≫ ((tV.app ⟨b⟩).toFunctor.obj x.snd).iso.hom
                  = eqToHom (congrArg ((p.app ⟨b⟩).toFunctor.obj) (hAfst b x.fst).symm) ≫ ((p.app ⟨b⟩).toFunctor.map ((CategoricalPullback.π₁ _ _).mapIso x.iso).hom ≫ ((tV.app ⟨b⟩).toFunctor.obj x.snd).iso.hom) := by
                    rw [Functor.map_comp, Functor.map_comp, hmap1, hmap3]
                    simp only [Category.assoc]
                    congr 1
                    congr 1
                    exact Category.id_comp _
                _ = eqToHom (congrArg ((p.app ⟨b⟩).toFunctor.obj) (hAfst b x.fst).symm) ≫ (eqToHom (congrArg ((p.app ⟨b⟩).toFunctor.obj) (hAfst b x.fst)) ≫ ((m.app ⟨b⟩).toFunctor.obj ((ofA.app ⟨b⟩).toFunctor.obj x.fst)).iso.hom ≫ eqToHom (congrArg ((g.app ⟨b⟩).toFunctor.obj) (hAsnd b ((ofA.app ⟨b⟩).toFunctor.obj x.fst))) ≫ (g.app ⟨b⟩).toFunctor.map (hmid b x).hom) := by
                    rw [hCV]
                _ = (((m.app ⟨b⟩).toFunctor.obj ((ofA.app ⟨b⟩).toFunctor.obj x.fst)).iso.hom ≫ eqToHom (congrArg ((g.app ⟨b⟩).toFunctor.obj) (hAsnd b ((ofA.app ⟨b⟩).toFunctor.obj x.fst)))) ≫ (g.app ⟨b⟩).toFunctor.map (hmid b x).hom := by
                    simp only [← Category.assoc, eqToHom_trans, show eqToHom ((congrArg ((p.app ⟨b⟩).toFunctor.obj) (hAfst b x.fst).symm).trans (congrArg ((p.app ⟨b⟩).toFunctor.obj) (hAfst b x.fst))) = 𝟙 _ from rfl, Category.id_comp]
                _ = ((m.app ⟨b⟩).toFunctor.obj ((ofA.app ⟨b⟩).toFunctor.obj x.fst)).iso.hom ≫ (g.app ⟨b⟩).toFunctor.map (eqToHom (hAsnd b ((ofA.app ⟨b⟩).toFunctor.obj x.fst)) ≫ ((hmid b x).hom ≫ eqToHom (htVsnd b x.snd).symm)) := by
                    simp only [Functor.map_comp, hmap2, hmap4, Category.assoc, Category.comp_id]
)⟩
      map := fun φ => ⟨((ofPresheafHom (yoneda.map a)).app ⟨b⟩).toFunctor.map φ.fst, φ.snd, by
        rename_i x y
        let ofV : (schemeStack Z).toSchPseudofunctor ⟶ (schemeStack V).toSchPseudofunctor := ofPresheafHom (yoneda.map v)
        let sZ : (schemeStack Z).toSchPseudofunctor ⟶ S.toSchPseudofunctor := ofV.vcomp g
        let fstZ := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p sZ
        let sndZ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p sZ
        let tV : (schemeStack W).toSchPseudofunctor ⟶ (twoFibreProductStack p g).toSchPseudofunctor := twoFibreProductLift.{u, u + 1} p g (tZ ≫ fstZ) ((tZ ≫ sndZ) ≫ ofV) htVcell
        let ofA : (schemeStack D).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor := ofPresheafHom (yoneda.map a)
        let ofC : (schemeStack U).toSchPseudofunctor ⟶ (schemeStack V).toSchPseudofunctor := ofPresheafHom (yoneda.map c)
        let ofR : (schemeStack D).toSchPseudofunctor ⟶ (schemeStack Z).toSchPseudofunctor := ofPresheafHom (yoneda.map r)
        let fstV := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p g
        let sndV := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p g
        let LZ : (schemeStack D).toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} p sZ := twoFibreProductLift.{u, u + 1} p sZ A₀ ofR θ
        have hAfst : ∀ (b : Scheme.{u}ᵒᵖ) (d : (schemeStack D).toSchPseudofunctor.obj ⟨b⟩), (A₀.app ⟨b⟩).toFunctor.obj d = ((m ≫ fstV).app ⟨b⟩).toFunctor.obj ((ofA.app ⟨b⟩).toFunctor.obj d) := fun b d => congrArg (fun F => ((F.app ⟨b⟩).toFunctor.obj d)) hA₀
        have hAsnd : ∀ (b : Scheme.{u}ᵒᵖ) (u : (schemeStack U).toSchPseudofunctor.obj ⟨b⟩), ((m ≫ sndV).app ⟨b⟩).toFunctor.obj u = (ofC.app ⟨b⟩).toFunctor.obj u := fun b u => congrArg (fun F => ((F.app ⟨b⟩).toFunctor.obj u)) hm
        have htVfst : ∀ (b : Scheme.{u}ᵒᵖ) (w : (schemeStack W).toSchPseudofunctor.obj ⟨b⟩), ((tV.app ⟨b⟩).toFunctor.obj w).fst = ((tZ.app ⟨b⟩).toFunctor.obj w).fst := fun b w => rfl
        have htVsnd : ∀ (b : Scheme.{u}ᵒᵖ) (w : (schemeStack W).toSchPseudofunctor.obj ⟨b⟩), ((tV.app ⟨b⟩).toFunctor.obj w).snd = (ofV.app ⟨b⟩).toFunctor.obj ((tZ.app ⟨b⟩).toFunctor.obj w).snd := fun b w => rfl
        have hLZsnd : ∀ (b : Scheme.{u}ᵒᵖ) (d : (schemeStack D).toSchPseudofunctor.obj ⟨b⟩), (((twoFibreProductLift.{u, u + 1} p ((ofPresheafHom (yoneda.map v)).vcomp g) A₀ (ofPresheafHom (yoneda.map r)) θ).app ⟨b⟩).toFunctor.obj d).snd = ((ofR.app ⟨b⟩).toFunctor.obj d) := fun b d => rfl
        have htVmapfst : ∀ (b : Scheme.{u}ᵒᵖ) {w w' : (schemeStack W).toSchPseudofunctor.obj ⟨b⟩} (φ : w ⟶ w'), (((tV.app ⟨b⟩).toFunctor.map φ).fst) = ((tZ.app ⟨b⟩).toFunctor.map φ).fst := by
          intro b w w' φ
          rfl
        have hLZmapfst : ∀ (b : Scheme.{u}ᵒᵖ) {d d' : (schemeStack D).toSchPseudofunctor.obj ⟨b⟩} (φ : d ⟶ d'), (((LZ.app ⟨b⟩).toFunctor.map φ).fst) = (A₀.app ⟨b⟩).toFunctor.map φ := by
          intro b d d' φ
          rfl
        have hsub : ∀ {T : Scheme.{u}} {b : Scheme.{u}ᵒᵖ} {x y : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩} (φ ψ : x ⟶ y), φ = ψ := by
          intro T b x y φ ψ
          rcases φ with ⟨φ⟩
          rcases ψ with ⟨ψ⟩
          rfl
        have hAmap' : ∀ (b : Scheme.{u}ᵒᵖ) {d d' : (schemeStack D).toSchPseudofunctor.obj ⟨b⟩} (φ : d ⟶ d'), eqToHom (hAfst b d).symm ≫ (A₀.app ⟨b⟩).toFunctor.map φ ≫ eqToHom (hAfst b d') = ((m ≫ fstV).app ⟨b⟩).toFunctor.map ((ofA.app ⟨b⟩).toFunctor.map φ) := by
          intro b d d' φ
          have transport_map : ∀ {F G : (schemeStack D).toSchPseudofunctor.obj ⟨b⟩ ⥤ X.toSchPseudofunctor.obj ⟨b⟩} (h : F = G) {x x' : (schemeStack D).toSchPseudofunctor.obj ⟨b⟩} (ψ : x ⟶ x'), eqToHom (congrArg (fun H => H.obj x) h).symm ≫ F.map ψ ≫ eqToHom (congrArg (fun H => H.obj x') h) = G.map ψ := by
            intro F G h x x' ψ
            subst h
            simp
          have hG : (A₀.app ⟨b⟩).toFunctor = ((ofA ≫ (m ≫ fstV)).app ⟨b⟩).toFunctor := congrArg (fun F => (F.app ⟨b⟩).toFunctor) hA₀
          exact transport_map hG φ
        apply CategoricalPullback.hom_ext
        · change ((m ≫ fstV).app ⟨b⟩).toFunctor.map ((ofA.app ⟨b⟩).toFunctor.map φ.fst) ≫ (eqToHom (hAfst b y.fst).symm ≫ (((CategoricalPullback.π₁ _ _).mapIso y.iso).hom ≫ eqToHom (htVfst b y.snd).symm)) = (eqToHom (hAfst b x.fst).symm ≫ (((CategoricalPullback.π₁ _ _).mapIso x.iso).hom ≫ eqToHom (htVfst b x.snd).symm)) ≫ ((tV.app ⟨b⟩).toFunctor.map φ.snd).fst
          rw [htVmapfst]
          have hφ : (A₀.app ⟨b⟩).toFunctor.map φ.fst ≫ ((CategoricalPullback.π₁ _ _).mapIso y.iso).hom = ((CategoricalPullback.π₁ _ _).mapIso x.iso).hom ≫ ((tZ.app ⟨b⟩).toFunctor.map φ.snd).fst := by
            have h := congrArg CategoricalPullback.Hom.fst φ.w
            change ((LZ.app ⟨b⟩).toFunctor.map φ.fst).fst ≫ y.iso.hom.fst = x.iso.hom.fst ≫ ((tZ.app ⟨b⟩).toFunctor.map φ.snd).fst at h
            rw [hLZmapfst] at h
            exact h
          rw [← hAmap' b φ.fst]
          repeat erw [Category.assoc]
          rw [← Category.assoc (eqToHom (hAfst b y.fst)) (eqToHom (hAfst b y.fst).symm) (((CategoricalPullback.π₁ _ _).mapIso y.iso).hom ≫ eqToHom (htVfst b y.snd).symm), eqToHom_trans, show eqToHom ((hAfst b y.fst).trans (hAfst b y.fst).symm) = 𝟙 _ from rfl]
          erw [Category.id_comp]
          erw [show eqToHom (htVfst b y.snd).symm = 𝟙 _ from rfl, show eqToHom (htVfst b x.snd).symm = 𝟙 _ from rfl]
          erw [Category.comp_id, Category.id_comp]
          erw [hφ]
        · exact hsub _ _
⟩
      map_id := by
        intro x
        ext <;> simp
      map_comp := by
        intro x y z φ ψ
        ext <;> simp }

set_option backward.isDefEq.respectTransparency false in
private lemma fwdEssSurj
    {X S : StackInGroupoids.{u}} (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    {V U Z D : Scheme.{u}} (g : (schemeStack V).toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (m : (schemeStack U).toSchPseudofunctor ⟶ (twoFibreProductStack p g).toSchPseudofunctor)
    (c : U ⟶ V) (v : Z ⟶ V) (a : D ⟶ U) (r : D ⟶ Z)
    (ha : IsPullback a r c v)
    (hm : m ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p g =
      ofPresheafHom (yoneda.map c))
    (A₀ : (schemeStack D).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (hA₀ : A₀ = ofPresheafHom (yoneda.map a) ≫
      (m ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p g))
    (e : (ofPresheafHom (yoneda.map a) ≫ ofPresheafHom (yoneda.map c)) ≅
      (ofPresheafHom (yoneda.map r) ≫ ofPresheafHom (yoneda.map v)))
    (he : e = Pseudofunctor.ofPresheafMapCompIsoOfEq
      ((yoneda.map_comp a c).symm.trans ((congrArg yoneda.map ha.w).trans
        (yoneda.map_comp r v))))
    (θ : A₀ ≫ p ≅ ofPresheafHom (yoneda.map r) ≫ ((ofPresheafHom (yoneda.map v)).vcomp g))
    (hθ : θ = (by
      let Fst := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p g
      let Snd := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p g
      let ofA : (schemeStack D).toSchPseudofunctor ⟶
          (schemeStack U).toSchPseudofunctor := ofPresheafHom (yoneda.map a)
      let ofC : (schemeStack U).toSchPseudofunctor ⟶
          (schemeStack V).toSchPseudofunctor := ofPresheafHom (yoneda.map c)
      let ofR : (schemeStack D).toSchPseudofunctor ⟶
          (schemeStack Z).toSchPseudofunctor := ofPresheafHom (yoneda.map r)
      let ofV : (schemeStack Z).toSchPseudofunctor ⟶
          (schemeStack V).toSchPseudofunctor := ofPresheafHom (yoneda.map v)
      calc A₀ ≫ p
          ≅ (ofA ≫ (m ≫ Fst)) ≫ p := eqToIso (congrArg (· ≫ p) hA₀)
        _ ≅ ofA ≫ ((m ≫ Fst) ≫ p) := α_ ofA (m ≫ Fst) p
        _ ≅ ofA ≫ (m ≫ (Fst ≫ p)) := whiskerLeftIso ofA (α_ m Fst p)
        _ ≅ ofA ≫ (m ≫ (Snd ≫ g)) :=
          whiskerLeftIso ofA (whiskerLeftIso m (twoFibreProductComm.{u, u + 1} p g))
        _ ≅ ofA ≫ ((m ≫ Snd) ≫ g) := whiskerLeftIso ofA (α_ m Snd g).symm
        _ ≅ ofA ≫ (ofC ≫ g) := whiskerLeftIso ofA (whiskerRightIso (eqToIso hm) g)
        _ ≅ (ofA ≫ ofC) ≫ g := (α_ ofA ofC g).symm
        _ ≅ (ofR ≫ ofV) ≫ g := whiskerRightIso e g
        _ ≅ ofR ≫ (ofV ≫ g) := α_ ofR ofV g))
    {W : Scheme.{u}}
    (tZ : (schemeStack W).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p ((ofPresheafHom (yoneda.map v)).vcomp g))
    (htVcell :
      let ofV : (schemeStack Z).toSchPseudofunctor ⟶
          (schemeStack V).toSchPseudofunctor := ofPresheafHom (yoneda.map v)
      let sZ := ofV.vcomp g
      let fstZ := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p sZ
      let sndZ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p sZ
      (tZ ≫ fstZ) ≫ p ≅ ((tZ ≫ sndZ) ≫ ofV) ≫ g)
    (hhtVcell : htVcell = (by
      let ofV : (schemeStack Z).toSchPseudofunctor ⟶
          (schemeStack V).toSchPseudofunctor := ofPresheafHom (yoneda.map v)
      let sZ := ofV.vcomp g
      let fstZ := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p sZ
      let sndZ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p sZ
      exact (α_ tZ fstZ p) ≪≫
        whiskerLeftIso tZ (twoFibreProductComm.{u, u + 1} p sZ) ≪≫
        whiskerLeftIso tZ (α_ sndZ ofV g).symm ≪≫
        (α_ tZ (sndZ ≫ ofV) g).symm ≪≫
        whiskerRightIso (α_ tZ sndZ ofV).symm g)) :
    ∀ b : Scheme.{u}ᵒᵖ, (atlasChartFwdFunctor p g m c v a r ha hm A₀ hA₀ e he θ hθ tZ htVcell hhtVcell b).EssSurj := by
  intro b
  let ofV : (schemeStack Z).toSchPseudofunctor ⟶
      (schemeStack V).toSchPseudofunctor := ofPresheafHom (yoneda.map v)
  let sZ : (schemeStack Z).toSchPseudofunctor ⟶ S.toSchPseudofunctor := ofV.vcomp g
  let fstZ := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p sZ
  let sndZ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p sZ
  let tV : (schemeStack W).toSchPseudofunctor ⟶
      (twoFibreProductStack p g).toSchPseudofunctor :=
    twoFibreProductLift.{u, u + 1} p g (tZ ≫ fstZ) ((tZ ≫ sndZ) ≫ ofV) htVcell
  let ofA : (schemeStack D).toSchPseudofunctor ⟶
      (schemeStack U).toSchPseudofunctor := ofPresheafHom (yoneda.map a)
  let ofC : (schemeStack U).toSchPseudofunctor ⟶
      (schemeStack V).toSchPseudofunctor := ofPresheafHom (yoneda.map c)
  let ofR : (schemeStack D).toSchPseudofunctor ⟶
      (schemeStack Z).toSchPseudofunctor := ofPresheafHom (yoneda.map r)
  let fstV := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p g
  let sndV := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p g
  let LZ : (schemeStack D).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p sZ :=
    twoFibreProductLift.{u, u + 1} p sZ A₀ ofR θ
  have hAfst : ∀ (b : Scheme.{u}ᵒᵖ) (d : (schemeStack D).toSchPseudofunctor.obj ⟨b⟩),
      (A₀.app ⟨b⟩).toFunctor.obj d =
        ((m ≫ fstV).app ⟨b⟩).toFunctor.obj ((ofA.app ⟨b⟩).toFunctor.obj d) :=
    fun b d => congrArg (fun F => ((F.app ⟨b⟩).toFunctor.obj d)) hA₀
  have hAsnd : ∀ (b : Scheme.{u}ᵒᵖ) (u : (schemeStack U).toSchPseudofunctor.obj ⟨b⟩),
      ((m ≫ sndV).app ⟨b⟩).toFunctor.obj u = (ofC.app ⟨b⟩).toFunctor.obj u :=
    fun b u => congrArg (fun F => ((F.app ⟨b⟩).toFunctor.obj u)) hm
  have htVfst : ∀ (b : Scheme.{u}ᵒᵖ) (w : (schemeStack W).toSchPseudofunctor.obj ⟨b⟩),
      ((tV.app ⟨b⟩).toFunctor.obj w).fst = ((tZ.app ⟨b⟩).toFunctor.obj w).fst :=
    fun b w => rfl
  have htVsnd : ∀ (b : Scheme.{u}ᵒᵖ) (w : (schemeStack W).toSchPseudofunctor.obj ⟨b⟩),
      ((tV.app ⟨b⟩).toFunctor.obj w).snd =
        (ofV.app ⟨b⟩).toFunctor.obj ((tZ.app ⟨b⟩).toFunctor.obj w).snd :=
    fun b w => rfl
  have htVmapfst : ∀ (b : Scheme.{u}ᵒᵖ) {w w' : (schemeStack W).toSchPseudofunctor.obj ⟨b⟩}
      (φ : w ⟶ w'), (((tV.app ⟨b⟩).toFunctor.map φ).fst) =
        ((tZ.app ⟨b⟩).toFunctor.map φ).fst := by
    intro b w w' φ
    rfl
  have hsub : ∀ {T : Scheme.{u}} {b : Scheme.{u}ᵒᵖ}
      {x y : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩} (φ ψ : x ⟶ y), φ = ψ := by
    intro T b x y φ ψ
    rcases φ with ⟨φ⟩
    rcases ψ with ⟨ψ⟩
    rfl
  have key := fwdKey p g m c v a r ha hm A₀ hA₀ e he θ hθ tZ htVcell hhtVcell
  refine ⟨?_⟩
  intro y
  obtain ⟨u, w, η⟩ := y
  have hcompat : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b u ≫ c =
      Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Z) b
        ((tZ.app ⟨b⟩).toFunctor.obj w).snd ≫ v := by
    have h := Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj V) η.hom.snd
    have h1 : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) b
          ((m.app ⟨b⟩).toFunctor.obj u).snd =
        Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) b
          ((ofC.app ⟨b⟩).toFunctor.obj u) :=
      congrArg _ (hAsnd b u)
    exact h1.symm.trans h
  let dpt : b.unop ⟶ D :=
    ha.lift (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b u)
      (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Z) b
        ((tZ.app ⟨b⟩).toFunctor.obj w).snd) hcompat
  have hdpt_a : dpt ≫ a =
      Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b u := ha.lift_fst _ _ _
  have hdpt_r : dpt ≫ r =
      Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Z) b
        ((tZ.app ⟨b⟩).toFunctor.obj w).snd := ha.lift_snd _ _ _
  let dobj : (schemeStack D).toSchPseudofunctor.obj ⟨b⟩ :=
    (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj D) b).symm dpt
  have hu : (ofA.app ⟨b⟩).toFunctor.obj dobj = u := by
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b).injective
    change dpt ≫ a = Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b u
    exact hdpt_a
  have hmbiso : ((m.app ⟨b⟩).toFunctor.obj ((ofA.app ⟨b⟩).toFunctor.obj dobj)).iso.hom =
      eqToHom (congrArg ((p.app ⟨b⟩).toFunctor.obj)
        (congrArg (fun u => ((m.app ⟨b⟩).toFunctor.obj u).fst) hu)) ≫
      ((m.app ⟨b⟩).toFunctor.obj u).iso.hom ≫
      eqToHom (congrArg ((g.app ⟨b⟩).toFunctor.obj)
        (congrArg (fun u => ((m.app ⟨b⟩).toFunctor.obj u).snd) hu)).symm := by
    have hgen : ∀ {u₁ u₂ : (schemeStack U).toSchPseudofunctor.obj ⟨b⟩} (h : u₁ = u₂),
        ((m.app ⟨b⟩).toFunctor.obj u₁).iso.hom =
          eqToHom (congrArg ((p.app ⟨b⟩).toFunctor.obj)
            (congrArg (fun u => ((m.app ⟨b⟩).toFunctor.obj u).fst) h)) ≫
          ((m.app ⟨b⟩).toFunctor.obj u₂).iso.hom ≫
          eqToHom (congrArg ((g.app ⟨b⟩).toFunctor.obj)
            (congrArg (fun u => ((m.app ⟨b⟩).toFunctor.obj u).snd) h)).symm := by
      intro u₁ u₂ h
      subst h
      simp
    exact hgen hu
  have hφz : (ofR.app ⟨b⟩).toFunctor.obj dobj ⟶ ((tZ.app ⟨b⟩).toFunctor.obj w).snd :=
    (Pseudofunctor.ofPresheaf.isoMk (P := yoneda.obj Z) (X := b) (by
      change dpt ≫ r =
        Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Z) b
          ((tZ.app ⟨b⟩).toFunctor.obj w).snd
      exact hdpt_r)).hom
  refine ⟨⟨dobj, w, ?_⟩, ⟨?_⟩⟩
  · refine CategoricalPullback.mkIso
      (eqToIso (hAfst b dobj) ≪≫
        eqToIso (congrArg (fun u => ((m.app ⟨b⟩).toFunctor.obj u).fst) hu) ≪≫
        (CategoricalPullback.π₁ _ _).mapIso η ≪≫ eqToIso (htVfst b w))
      (Pseudofunctor.ofPresheaf.isoMk (P := yoneda.obj Z) (X := b) (by
        change dpt ≫ r =
          Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Z) b
            ((tZ.app ⟨b⟩).toFunctor.obj w).snd
        exact hdpt_r)) ?_
    apply (key b dobj w
      (eqToIso (hAfst b dobj) ≪≫
        eqToIso (congrArg (fun u => ((m.app ⟨b⟩).toFunctor.obj u).fst) hu) ≪≫
        (CategoricalPullback.π₁ _ _).mapIso η ≪≫ eqToIso (htVfst b w)) hφz
      (eqToHom (hAsnd b ((ofA.app ⟨b⟩).toFunctor.obj dobj)).symm ≫
        eqToHom (congrArg (fun u => ((m.app ⟨b⟩).toFunctor.obj u).snd) hu) ≫
        ((CategoricalPullback.π₂ _ _).mapIso η).hom ≫ eqToHom (htVsnd b w))).mpr
    have hη : (p.app ⟨b⟩).toFunctor.map ((CategoricalPullback.π₁ _ _).mapIso η).hom ≫
          (((twoFibreProductLift.{u, u + 1} p g (tZ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p ((ofPresheafHom (yoneda.map v)).vcomp g)) ((tZ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p ((ofPresheafHom (yoneda.map v)).vcomp g)) ≫ ofPresheafHom (yoneda.map v)) htVcell).app ⟨b⟩).toFunctor.obj w).iso.hom =
        ((m.app ⟨b⟩).toFunctor.obj u).iso.hom ≫
          (g.app ⟨b⟩).toFunctor.map ((CategoricalPullback.π₂ _ _).mapIso η).hom := η.hom.w
    have hmap1 : (p.app ⟨b⟩).toFunctor.map (eqToHom (hAfst b dobj)) =
        eqToHom (congrArg ((p.app ⟨b⟩).toFunctor.obj) (hAfst b dobj)) :=
      eqToHom_map _ _
    have hmapT : (p.app ⟨b⟩).toFunctor.map
          (eqToHom (congrArg (fun u => ((m.app ⟨b⟩).toFunctor.obj u).fst) hu)) =
        eqToHom (congrArg ((p.app ⟨b⟩).toFunctor.obj)
          (congrArg (fun u => ((m.app ⟨b⟩).toFunctor.obj u).fst) hu)) :=
      eqToHom_map _ _
    have hmapF : (p.app ⟨b⟩).toFunctor.map (eqToHom (htVfst b w)) =
        eqToHom (congrArg ((p.app ⟨b⟩).toFunctor.obj) (htVfst b w)) :=
      eqToHom_map _ _
    have hmapG1 : (g.app ⟨b⟩).toFunctor.map
          (eqToHom (hAsnd b ((ofA.app ⟨b⟩).toFunctor.obj dobj)).symm) =
        eqToHom (congrArg ((g.app ⟨b⟩).toFunctor.obj)
          (hAsnd b ((ofA.app ⟨b⟩).toFunctor.obj dobj)).symm) :=
      eqToHom_map _ _
    have hmapG2 : (g.app ⟨b⟩).toFunctor.map
          (eqToHom (congrArg (fun u => ((m.app ⟨b⟩).toFunctor.obj u).snd) hu)) =
        eqToHom (congrArg ((g.app ⟨b⟩).toFunctor.obj)
          (congrArg (fun u => ((m.app ⟨b⟩).toFunctor.obj u).snd) hu)) :=
      eqToHom_map _ _
    have hmapG3 : (g.app ⟨b⟩).toFunctor.map (eqToHom (htVsnd b w)) =
        eqToHom (congrArg ((g.app ⟨b⟩).toFunctor.obj) (htVsnd b w)) :=
      eqToHom_map _ _
    erw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom]
    repeat erw [eqToIso.hom]
    simp only [Functor.map_comp]
    rw [hmap1]
    erw [hmapT, hmapF, hmapG1, hmapG2]
    erw [Functor.map_comp]
    erw [hmapG3]
    repeat erw [Category.assoc]
    rw [show eqToHom (congrArg ((p.app ⟨b⟩).toFunctor.obj) (htVfst b w)) = 𝟙 _ from rfl,
      show eqToHom (congrArg ((g.app ⟨b⟩).toFunctor.obj) (htVsnd b w)) = 𝟙 _ from rfl]
    erw [Category.comp_id, Category.id_comp]
    rw [hmbiso]
    repeat erw [Category.assoc]
    erw [← Category.assoc (eqToHom (congrArg ((g.app ⟨b⟩).toFunctor.obj)
        (hAsnd b ((ofA.app ⟨b⟩).toFunctor.obj dobj))))
      (eqToHom (congrArg ((g.app ⟨b⟩).toFunctor.obj)
        (hAsnd b ((ofA.app ⟨b⟩).toFunctor.obj dobj)).symm)) _]
    rw [eqToHom_trans,
      show eqToHom ((congrArg ((g.app ⟨b⟩).toFunctor.obj)
        (hAsnd b ((ofA.app ⟨b⟩).toFunctor.obj dobj))).trans
        (congrArg ((g.app ⟨b⟩).toFunctor.obj)
          (hAsnd b ((ofA.app ⟨b⟩).toFunctor.obj dobj)).symm)) = 𝟙 _ from rfl]
    erw [Category.id_comp]
    erw [← Category.assoc
      (eqToHom (congrArg ((g.app ⟨b⟩).toFunctor.obj)
        (congrArg (fun u => ((m.app ⟨b⟩).toFunctor.obj u).snd) hu)).symm)
      (eqToHom (congrArg ((g.app ⟨b⟩).toFunctor.obj)
        (congrArg (fun u => ((m.app ⟨b⟩).toFunctor.obj u).snd) hu))) _]
    rw [eqToHom_trans,
      show eqToHom ((congrArg ((g.app ⟨b⟩).toFunctor.obj)
        (congrArg (fun u => ((m.app ⟨b⟩).toFunctor.obj u).snd) hu)).symm.trans
        (congrArg ((g.app ⟨b⟩).toFunctor.obj)
          (congrArg (fun u => ((m.app ⟨b⟩).toFunctor.obj u).snd) hu))) = 𝟙 _ from rfl]
    erw [Category.id_comp]
    first | erw [hη, Category.comp_id] | erw [hη]
  · refine CategoricalPullback.mkIso (eqToIso hu) (Iso.refl _) ?_
    apply CategoricalPullback.hom_ext
    · change ((m ≫ fstV).app ⟨b⟩).toFunctor.map (eqToHom hu) ≫ η.hom.fst =
        (eqToHom (hAfst b dobj).symm ≫
          ((eqToHom (hAfst b dobj) ≫
            (eqToHom (congrArg (fun u => ((m.app ⟨b⟩).toFunctor.obj u).fst) hu) ≫
              (η.hom.fst ≫ eqToHom (htVfst b w)))) ≫
            eqToHom (htVfst b w).symm)) ≫
          ((tV.app ⟨b⟩).toFunctor.map (𝟙 w)).fst
      have h2 : ((tZ.app ⟨b⟩).toFunctor.map (𝟙 w)).fst = 𝟙 _ := by
        simp
      rw [htVmapfst, h2]
      erw [eqToHom_map]
      repeat erw [Category.assoc]
      erw [← Category.assoc (eqToHom (hAfst b dobj).symm) (eqToHom (hAfst b dobj)) _]
      rw [eqToHom_trans,
        show eqToHom ((hAfst b dobj).symm.trans (hAfst b dobj)) = 𝟙 _ from rfl]
      erw [← Category.assoc (eqToHom (htVfst b w)) (eqToHom (htVfst b w).symm) _]
      rw [eqToHom_trans,
        show eqToHom ((htVfst b w).trans (htVfst b w).symm) = 𝟙 _ from rfl]
      repeat erw [Category.id_comp, Category.comp_id]
      rw [Category.comp_id]
    · exact hsub _ _


set_option backward.isDefEq.respectTransparency false in
/-- The forward fibre comparison of a pulled-back scheme chart is an equivalence. -/
theorem fwdFunctor_isEquivalence
    {X S : StackInGroupoids.{u}} (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    {V U Z D : Scheme.{u}} (g : (schemeStack V).toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (m : (schemeStack U).toSchPseudofunctor ⟶ (twoFibreProductStack p g).toSchPseudofunctor)
    (c : U ⟶ V) (v : Z ⟶ V) (a : D ⟶ U) (r : D ⟶ Z)
    (ha : IsPullback a r c v)
    (hm : m ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p g =
      ofPresheafHom (yoneda.map c))
    (A₀ : (schemeStack D).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (hA₀ : A₀ = ofPresheafHom (yoneda.map a) ≫
      (m ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p g))
    (e : (ofPresheafHom (yoneda.map a) ≫ ofPresheafHom (yoneda.map c)) ≅
      (ofPresheafHom (yoneda.map r) ≫ ofPresheafHom (yoneda.map v)))
    (he : e = Pseudofunctor.ofPresheafMapCompIsoOfEq
      ((yoneda.map_comp a c).symm.trans ((congrArg yoneda.map ha.w).trans
        (yoneda.map_comp r v))))
    (θ : A₀ ≫ p ≅ ofPresheafHom (yoneda.map r) ≫ ((ofPresheafHom (yoneda.map v)).vcomp g))
    (hθ : θ = (by
      let Fst := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p g
      let Snd := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p g
      let ofA : (schemeStack D).toSchPseudofunctor ⟶
          (schemeStack U).toSchPseudofunctor := ofPresheafHom (yoneda.map a)
      let ofC : (schemeStack U).toSchPseudofunctor ⟶
          (schemeStack V).toSchPseudofunctor := ofPresheafHom (yoneda.map c)
      let ofR : (schemeStack D).toSchPseudofunctor ⟶
          (schemeStack Z).toSchPseudofunctor := ofPresheafHom (yoneda.map r)
      let ofV : (schemeStack Z).toSchPseudofunctor ⟶
          (schemeStack V).toSchPseudofunctor := ofPresheafHom (yoneda.map v)
      calc A₀ ≫ p
          ≅ (ofA ≫ (m ≫ Fst)) ≫ p := eqToIso (congrArg (· ≫ p) hA₀)
        _ ≅ ofA ≫ ((m ≫ Fst) ≫ p) := α_ ofA (m ≫ Fst) p
        _ ≅ ofA ≫ (m ≫ (Fst ≫ p)) := whiskerLeftIso ofA (α_ m Fst p)
        _ ≅ ofA ≫ (m ≫ (Snd ≫ g)) :=
          whiskerLeftIso ofA (whiskerLeftIso m (twoFibreProductComm.{u, u + 1} p g))
        _ ≅ ofA ≫ ((m ≫ Snd) ≫ g) := whiskerLeftIso ofA (α_ m Snd g).symm
        _ ≅ ofA ≫ (ofC ≫ g) := whiskerLeftIso ofA (whiskerRightIso (eqToIso hm) g)
        _ ≅ (ofA ≫ ofC) ≫ g := (α_ ofA ofC g).symm
        _ ≅ (ofR ≫ ofV) ≫ g := whiskerRightIso e g
        _ ≅ ofR ≫ (ofV ≫ g) := α_ ofR ofV g))
    {W : Scheme.{u}}
    (tZ : (schemeStack W).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p ((ofPresheafHom (yoneda.map v)).vcomp g))
    (htVcell :
      let ofV : (schemeStack Z).toSchPseudofunctor ⟶
          (schemeStack V).toSchPseudofunctor := ofPresheafHom (yoneda.map v)
      let sZ := ofV.vcomp g
      let fstZ := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p sZ
      let sndZ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p sZ
      (tZ ≫ fstZ) ≫ p ≅ ((tZ ≫ sndZ) ≫ ofV) ≫ g)
    (hhtVcell : htVcell = (by
      let ofV : (schemeStack Z).toSchPseudofunctor ⟶
          (schemeStack V).toSchPseudofunctor := ofPresheafHom (yoneda.map v)
      let sZ := ofV.vcomp g
      let fstZ := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p sZ
      let sndZ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p sZ
      exact (α_ tZ fstZ p) ≪≫
        whiskerLeftIso tZ (twoFibreProductComm.{u, u + 1} p sZ) ≪≫
        whiskerLeftIso tZ (α_ sndZ ofV g).symm ≪≫
        (α_ tZ (sndZ ≫ ofV) g).symm ≪≫
        whiskerRightIso (α_ tZ sndZ ofV).symm g)) :
    ∀ b : Scheme.{u}ᵒᵖ, (atlasChartFwdFunctor p g m c v a r ha hm A₀ hA₀ e he θ hθ tZ htVcell hhtVcell b).IsEquivalence := by
  let ofV : (schemeStack Z).toSchPseudofunctor ⟶
      (schemeStack V).toSchPseudofunctor := ofPresheafHom (yoneda.map v)
  let sZ : (schemeStack Z).toSchPseudofunctor ⟶ S.toSchPseudofunctor := ofV.vcomp g
  let fstZ := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p sZ
  let sndZ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p sZ
  let tV : (schemeStack W).toSchPseudofunctor ⟶
      (twoFibreProductStack p g).toSchPseudofunctor :=
    twoFibreProductLift.{u, u + 1} p g (tZ ≫ fstZ) ((tZ ≫ sndZ) ≫ ofV) htVcell
  let ofA : (schemeStack D).toSchPseudofunctor ⟶
      (schemeStack U).toSchPseudofunctor := ofPresheafHom (yoneda.map a)
  let fstV := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p g
  have hAfst : ∀ (b : Scheme.{u}ᵒᵖ) (d : (schemeStack D).toSchPseudofunctor.obj ⟨b⟩),
      (A₀.app ⟨b⟩).toFunctor.obj d =
        ((m ≫ fstV).app ⟨b⟩).toFunctor.obj ((ofA.app ⟨b⟩).toFunctor.obj d) :=
    fun b d => congrArg (fun F => ((F.app ⟨b⟩).toFunctor.obj d)) hA₀
  have htVfst : ∀ (b : Scheme.{u}ᵒᵖ) (w : (schemeStack W).toSchPseudofunctor.obj ⟨b⟩),
      ((tV.app ⟨b⟩).toFunctor.obj w).fst = ((tZ.app ⟨b⟩).toFunctor.obj w).fst :=
    fun b w => rfl
  have htVmapfst : ∀ (b : Scheme.{u}ᵒᵖ) {w w' : (schemeStack W).toSchPseudofunctor.obj ⟨b⟩}
      (φ : w ⟶ w'), (((tV.app ⟨b⟩).toFunctor.map φ).fst) =
        ((tZ.app ⟨b⟩).toFunctor.map φ).fst := by
    intro b w w' φ
    rfl
  have hsub : ∀ {T : Scheme.{u}} {b : Scheme.{u}ᵒᵖ}
      {x y : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩} (φ ψ : x ⟶ y), φ = ψ := by
    intro T b x y φ ψ
    rcases φ with ⟨φ⟩
    rcases ψ with ⟨ψ⟩
    rfl
  let Fwd := atlasChartFwdFunctor p g m c v a r ha hm A₀ hA₀ e he θ hθ tZ htVcell hhtVcell
  have hFwdFaithful : ∀ b : Scheme.{u}ᵒᵖ, (Fwd b).Faithful := by
    intro b
    refine ⟨?_⟩
    intro x y φ ψ h
    apply CategoricalPullback.hom_ext
    · exact hsub _ _
    · exact congrArg (fun ψ => ψ.snd) h
  have hFwdFull : ∀ b : Scheme.{u}ᵒᵖ, (Fwd b).Full := by
    intro b
    refine ⟨?_⟩
    intro x y ψ
    obtain ⟨d, w, ε⟩ := x
    obtain ⟨d', w', ε'⟩ := y
    have hU : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj D) b d ≫ a =
        Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj D) b d' ≫ a := by
      have h := Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj U) ψ.fst
      change Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj D) b d ≫ a =
        Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj D) b d' ≫ a
      exact h
    have hW : w = w' :=
      (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj W) b).injective
        (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj W) ψ.snd)
    have hxZ : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj D) b d ≫ r =
        Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Z) b ((tZ.app ⟨b⟩).toFunctor.obj w).snd := by
      have h := Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj Z) ε.hom.snd
      change Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj D) b d ≫ r =
        Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Z) b
          ((tZ.app ⟨b⟩).toFunctor.obj w).snd at h
      exact h
    have hyZ : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj D) b d' ≫ r =
        Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Z) b ((tZ.app ⟨b⟩).toFunctor.obj w').snd := by
      have h := Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj Z) ε'.hom.snd
      change Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj D) b d' ≫ r =
        Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Z) b
          ((tZ.app ⟨b⟩).toFunctor.obj w').snd at h
      exact h
    have hdpt : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj D) b d =
        Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj D) b d' :=
      ha.hom_ext hU (by rw [hxZ, hyZ, hW])
    have hd : d = d' :=
      (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj D) b).injective hdpt
    subst hd
    subst hW
    have hε : ε'.hom = ε.hom := by
      apply CategoricalPullback.hom_ext
      · have hψ := congrArg CategoricalPullback.Hom.fst ψ.w
        change ((m.app ⟨b⟩).toFunctor.map ψ.fst).fst ≫
            (eqToHom (hAfst b d).symm ≫ (ε'.hom.fst ≫ eqToHom (htVfst b w).symm)) =
          (eqToHom (hAfst b d).symm ≫ (ε.hom.fst ≫ eqToHom (htVfst b w).symm)) ≫
            ((tV.app ⟨b⟩).toFunctor.map ψ.snd).fst at hψ
        rw [htVmapfst, hsub ψ.fst (𝟙 _), hsub ψ.snd (𝟙 _)] at hψ
        have h1 : ((m.app ⟨b⟩).toFunctor.map (𝟙 ((ofA.app ⟨b⟩).toFunctor.obj d))).fst = 𝟙 _ := by
          simp
          rfl
        have h2 : ((tZ.app ⟨b⟩).toFunctor.map (𝟙 w)).fst = 𝟙 _ := by
          simp
        erw [h1, h2] at hψ
        have hψ2 : eqToHom (hAfst b d).symm ≫ (ε'.hom.fst ≫ eqToHom (htVfst b w).symm) =
            eqToHom (hAfst b d).symm ≫ (ε.hom.fst ≫ eqToHom (htVfst b w).symm) := by
          set_option backward.isDefEq.respectTransparency false in
          calc eqToHom (hAfst b d).symm ≫ (ε'.hom.fst ≫ eqToHom (htVfst b w).symm)
              = 𝟙 _ ≫ (eqToHom (hAfst b d).symm ≫ (ε'.hom.fst ≫ eqToHom (htVfst b w).symm)) :=
                (Category.id_comp _).symm
            _ = (eqToHom (hAfst b d).symm ≫ (ε.hom.fst ≫ eqToHom (htVfst b w).symm)) ≫ 𝟙 _ :=
                hψ
            _ = eqToHom (hAfst b d).symm ≫ (ε.hom.fst ≫ eqToHom (htVfst b w).symm) :=
                Category.comp_id _
        exact (cancel_mono (eqToHom (htVfst b w).symm)).mp
          ((cancel_epi (eqToHom (hAfst b d).symm)).mp hψ2)
      · exact hsub _ _
    refine ⟨⟨𝟙 d, 𝟙 w, by simp [hε]⟩, ?_⟩
    apply CategoricalPullback.hom_ext <;> exact hsub _ _
  have hFwdEssSurj : ∀ b : Scheme.{u}ᵒᵖ, (Fwd b).EssSurj :=
    fun b => fwdEssSurj p g m c v a r ha hm A₀ hA₀ e he θ hθ tZ htVcell hhtVcell b
  have hFwdEquiv : ∀ b : Scheme.{u}ᵒᵖ, (Fwd b).IsEquivalence := by
    intro b
    haveI : (Fwd b).Faithful := hFwdFaithful b
    haveI : (Fwd b).Full := hFwdFull b
    haveI : (Fwd b).EssSurj := hFwdEssSurj b
    exact {}
  exact hFwdEquiv

end HodgeAtoms.Stack
