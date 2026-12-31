module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.atlas_chart_fwd_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.atlas_chart_fwd_functor.api

public section

open CategoryTheory Bicategory AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u
set_option backward.isDefEq.respectTransparency false in
/-- The first-component equation for `fwdNaturalIso`, isolated for its proof. -/
private lemma fwdNaturalIsoFst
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
    ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b')
      (x : TauCeti.Stack.twoFiberProduct.Fiber (twoFibreProductLift.{u, u + 1} p ((ofPresheafHom (yoneda.map v)).vcomp g) A₀ (ofPresheafHom (yoneda.map r)) θ) tZ b),
      ((m.app ⟨b'⟩).toFunctor.map (eqToIso ((fwdFunctor_obj_fst p g m c v a r ha hm A₀ hA₀ e he θ hθ tZ htVcell hhtVcell b' ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (twoFibreProductLift.{u, u + 1} p ((ofPresheafHom (yoneda.map v)).vcomp g) A₀ (ofPresheafHom (yoneda.map r)) θ) tZ u).obj x)).trans (congrArg ((ofPresheafHom (yoneda.map a)).app ⟨b'⟩).toFunctor.obj (TauCeti.Stack.twoFiberProduct.map_obj_fst _ _ u x))) ≪≫
        (Cat.Hom.toNatIso ((ofPresheafHom (yoneda.map a)).naturality u.toLoc)).app x.fst ≪≫
        (eqToIso ((TauCeti.Stack.twoFiberProduct.map_obj_fst _ _ u _).trans (congrArg ((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.obj (fwdFunctor_obj_fst p g m c v a r ha hm A₀ hA₀ e he θ hθ tZ htVcell hhtVcell b x)))).symm).hom).fst ≫
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} m (twoFibreProductLift.{u, u + 1} p g (tZ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p ((ofPresheafHom (yoneda.map v)).vcomp g)) ((tZ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p ((ofPresheafHom (yoneda.map v)).vcomp g)) ≫ ofPresheafHom (yoneda.map v)) htVcell) u).obj ((atlasChartFwdFunctor p g m c v a r ha hm A₀ hA₀ e he θ hθ tZ htVcell hhtVcell b).obj x)).iso.hom.fst =
      ((atlasChartFwdFunctor p g m c v a r ha hm A₀ hA₀ e he θ hθ tZ htVcell hhtVcell b').obj ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (twoFibreProductLift.{u, u + 1} p ((ofPresheafHom (yoneda.map v)).vcomp g) A₀ (ofPresheafHom (yoneda.map r)) θ) tZ u).obj x)).iso.hom.fst ≫
        (((twoFibreProductLift.{u, u + 1} p g (tZ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p ((ofPresheafHom (yoneda.map v)).vcomp g)) ((tZ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p ((ofPresheafHom (yoneda.map v)).vcomp g)) ≫ ofPresheafHom (yoneda.map v)) htVcell).app ⟨b'⟩).toFunctor.map (eqToIso ((fwdFunctor_obj_snd p g m c v a r ha hm A₀ hA₀ e he θ hθ tZ htVcell hhtVcell b' _).trans (TauCeti.Stack.twoFiberProduct.map_obj_snd _ _ u x)) ≪≫
        (eqToIso ((TauCeti.Stack.twoFiberProduct.map_obj_snd _ _ u _).trans (congrArg ((schemeStack W).toSchPseudofunctor.map u.toLoc).toFunctor.obj (fwdFunctor_obj_snd p g m c v a r ha hm A₀ hA₀ e he θ hθ tZ htVcell hhtVcell b x)))).symm).hom).fst := by
  intro b b' u x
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
  let ofR : (schemeStack D).toSchPseudofunctor ⟶
      (schemeStack Z).toSchPseudofunctor := ofPresheafHom (yoneda.map r)
  let fstV := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p g
  let LZ : (schemeStack D).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p sZ :=
    twoFibreProductLift.{u, u + 1} p sZ A₀ ofR θ
  let FwdFn := atlasChartFwdFunctor p g m c v a r ha hm A₀ hA₀ e he θ hθ tZ htVcell hhtVcell
  have htVfst : ∀ (c : Scheme.{u}ᵒᵖ) (w : (schemeStack W).toSchPseudofunctor.obj ⟨c⟩),
      ((tV.app ⟨c⟩).toFunctor.obj w).fst = ((tZ.app ⟨c⟩).toFunctor.obj w).fst :=
    fun c w => rfl
  have htransport : ∀ {F G : (schemeStack D).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
        (h : F = G),
        eqToHom (congrArg (fun H => ((H.app ⟨b'⟩).toFunctor.obj
          (((schemeStack D).toSchPseudofunctor.map u.toLoc).toFunctor.obj x.fst))) h).symm ≫
          (F.naturality u.toLoc).hom.toNatTrans.app x.fst =
        (G.naturality u.toLoc).hom.toNatTrans.app x.fst ≫
          eqToHom (congrArg (fun H => (((H.app ⟨b⟩) ≫
            (X.toSchPseudofunctor.map u.toLoc)).toFunctor.obj x.fst)) h).symm := by
      intro F G h
      subst h
      simp
  have hA0nat :
      eqToHom (congrArg (fun H => ((H.app ⟨b'⟩).toFunctor.obj
        (((schemeStack D).toSchPseudofunctor.map u.toLoc).toFunctor.obj x.fst))) hA₀).symm ≫
        (A₀.naturality u.toLoc).hom.toNatTrans.app x.fst =
      ((m.app ⟨b'⟩).toFunctor.map
        (((ofPresheafHom (yoneda.map a)).naturality u.toLoc).hom.toNatTrans.app x.fst)).fst ≫
      ((m.naturality u.toLoc).hom.toNatTrans.app
        (((ofPresheafHom (yoneda.map a)).app ⟨b⟩).toFunctor.obj x.fst)).fst ≫
      eqToHom (congrArg (fun H : (schemeStack D).toSchPseudofunctor ⟶
          X.toSchPseudofunctor => (((H.app ⟨b⟩) ≫
          (X.toSchPseudofunctor.map u.toLoc)).toFunctor.obj x.fst)) hA₀).symm := by
    rw [htransport hA₀,
      Pseudofunctor.StrongTrans.comp_naturality_hom_app (ofPresheafHom (yoneda.map a))
        (m ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p g) u.toLoc x.fst,
      Pseudofunctor.StrongTrans.comp_naturality_hom_app m
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p g) u.toLoc
        (((ofPresheafHom (yoneda.map a)).app ⟨b⟩).toFunctor.obj x.fst)]
    have e1 : ((m ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p g).app ⟨b'⟩).toFunctor.map
        (((ofPresheafHom (yoneda.map a)).naturality u.toLoc).hom.toNatTrans.app x.fst) =
      ((m.app ⟨b'⟩).toFunctor.map
        (((ofPresheafHom (yoneda.map a)).naturality u.toLoc).hom.toNatTrans.app x.fst)).fst := rfl
    have e2 : ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p g).naturality u.toLoc).hom.toNatTrans.app
        ((m.app ⟨b⟩).toFunctor.obj
          (((ofPresheafHom (yoneda.map a)).app ⟨b⟩).toFunctor.obj x.fst)) = 𝟙 _ := rfl
    have e3 : ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p g).app ⟨b'⟩).toFunctor.map
        ((m.naturality u.toLoc).hom.toNatTrans.app
          (((ofPresheafHom (yoneda.map a)).app ⟨b⟩).toFunctor.obj x.fst)) =
      ((m.naturality u.toLoc).hom.toNatTrans.app
        (((ofPresheafHom (yoneda.map a)).app ⟨b⟩).toFunctor.obj x.fst)).fst := rfl
    rw [e1, e2, e3]
    simp only [Category.assoc]
    erw [Category.id_comp]
  have htLZfst :
      (((twoFibreProductLift.{u, u + 1} p ((ofPresheafHom (yoneda.map v)).vcomp g) A₀
        (ofPresheafHom (yoneda.map r)) θ).naturality u.toLoc).hom.toNatTrans.app x.fst).fst =
      (A₀.naturality u.toLoc).hom.toNatTrans.app x.fst :=
    TauCeti.Stack.twoFiberProduct.liftNaturality_hom_app_fst.{u + 1, u} p
      ((ofPresheafHom (yoneda.map v)).vcomp g) A₀ (ofPresheafHom (yoneda.map r)) θ
      u.toLoc x.fst
  have htVinv :
      (((twoFibreProductLift.{u, u + 1} p g
        (tZ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p ((ofPresheafHom (yoneda.map v)).vcomp g))
        ((tZ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p ((ofPresheafHom (yoneda.map v)).vcomp g)) ≫
          ofPresheafHom (yoneda.map v)) htVcell).naturality u.toLoc).inv.toNatTrans.app
        x.snd).fst =
      ((tZ.naturality u.toLoc).inv.toNatTrans.app x.snd).fst := by
    have htVinv0 :
        (((twoFibreProductLift.{u, u + 1} p g
          (tZ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p ((ofPresheafHom (yoneda.map v)).vcomp g))
          ((tZ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p ((ofPresheafHom (yoneda.map v)).vcomp g)) ≫
            ofPresheafHom (yoneda.map v)) htVcell).naturality u.toLoc).inv.toNatTrans.app
          x.snd).fst =
        (((tZ ≫ TauCeti.Stack.twoFiberProduct.fst p
          ((ofPresheafHom (yoneda.map v)).vcomp g)).naturality u.toLoc).inv.toNatTrans.app
          x.snd) :=
      TauCeti.Stack.twoFiberProduct.liftNaturality_inv_app_fst.{u + 1, u} p g
        (tZ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p ((ofPresheafHom (yoneda.map v)).vcomp g))
        ((tZ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p ((ofPresheafHom (yoneda.map v)).vcomp g)) ≫
          ofPresheafHom (yoneda.map v)) htVcell u.toLoc x.snd
    rw [htVinv0,
      Pseudofunctor.StrongTrans.comp_naturality_inv_app tZ
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p ((ofPresheafHom (yoneda.map v)).vcomp g))
        u.toLoc x.snd]
    have e1 : ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p
        ((ofPresheafHom (yoneda.map v)).vcomp g)).naturality u.toLoc).inv.toNatTrans.app
        ((tZ.app ⟨b⟩).toFunctor.obj x.snd) = 𝟙 _ := rfl
    have e2 : ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p
        ((ofPresheafHom (yoneda.map v)).vcomp g)).app ⟨b'⟩).toFunctor.map
        ((tZ.naturality u.toLoc).inv.toNatTrans.app x.snd) =
      ((tZ.naturality u.toLoc).inv.toNatTrans.app x.snd).fst := rfl
    rw [e1, e2, Category.id_comp]
  have heqFst : ∀ {A B C : Type (u + 1)} [Category.{u} A] [Category.{u} B] [Category.{u} C]
      {F : A ⥤ B} {G : C ⥤ B} {y y' : CategoricalPullback F G} (h : y = y'),
      (eqToHom h).fst = eqToHom (congrArg CategoricalPullback.fst h) := by
    intro A B C _ _ _ F G y y' h
    cases h
    rfl
  have htVfstExp : ∀ (c : Scheme.{u}ᵒᵖ) (w : (schemeStack W).toSchPseudofunctor.obj ⟨c⟩),
      (((twoFibreProductLift.{u, u + 1} p g
        (tZ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p
          ((ofPresheafHom (yoneda.map v)).vcomp g))
        ((tZ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p
          ((ofPresheafHom (yoneda.map v)).vcomp g)) ≫
          ofPresheafHom (yoneda.map v)) htVcell).app ⟨c⟩).toFunctor.obj w).fst =
        ((tZ.app ⟨c⟩).toFunctor.obj w).fst :=
    fun c w => rfl
  have hmidfst : ∀ {y y' : (twoFibreProductStack p g).toSchPseudofunctor.obj ⟨b⟩}
      (φ : y ⟶ y'),
      (((twoFibreProductStack p g).toSchPseudofunctor.map u.toLoc).toFunctor.map φ).fst =
      ((X.toSchPseudofunctor.map u.toLoc).toFunctor.map φ.fst) := by
    intro y y' φ
    exact TauCeti.Stack.twoFiberProduct.map_map_fst'.{u + 1, u} p g u.toLoc φ
  have heqId : ∀ {Y : X.toSchPseudofunctor.obj ⟨b'⟩} (h : Y = Y), eqToHom h = 𝟙 Y := by
    intro Y h
    cases h
    rfl
  have hmNatTrans : ∀ {y y' : (schemeStack U).toSchPseudofunctor.obj ⟨b⟩} (h : y = y'),
      ((m.naturality u.toLoc).hom.toNatTrans.app y).fst =
      eqToHom (congrArg (fun z => ((m.app ⟨b'⟩).toFunctor.obj
        (((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.obj z)).fst) h) ≫
      ((m.naturality u.toLoc).hom.toNatTrans.app y').fst ≫
      eqToHom (congrArg ((X.toSchPseudofunctor.map u.toLoc).toFunctor.obj ∘ fun z =>
        ((m.app ⟨b⟩).toFunctor.obj z).fst) h.symm) := by
    intro y y' h
    cases h
    simp
  have htVinvTrans : ∀ {w w' : (schemeStack W).toSchPseudofunctor.obj ⟨b⟩} (h : w = w'),
      (((twoFibreProductLift.{u, u + 1} p g
        (tZ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p
          ((ofPresheafHom (yoneda.map v)).vcomp g))
        ((tZ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p
          ((ofPresheafHom (yoneda.map v)).vcomp g)) ≫
          ofPresheafHom (yoneda.map v)) htVcell).naturality u.toLoc).inv.toNatTrans.app
        w).fst =
      eqToHom (congrArg ((X.toSchPseudofunctor.map u.toLoc).toFunctor.obj ∘ fun z =>
        (((twoFibreProductLift.{u, u + 1} p g
          (tZ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p
            ((ofPresheafHom (yoneda.map v)).vcomp g))
          ((tZ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p
            ((ofPresheafHom (yoneda.map v)).vcomp g)) ≫
            ofPresheafHom (yoneda.map v)) htVcell).app ⟨b⟩).toFunctor.obj z).fst) h) ≫
      (((twoFibreProductLift.{u, u + 1} p g
        (tZ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p
          ((ofPresheafHom (yoneda.map v)).vcomp g))
        ((tZ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p
          ((ofPresheafHom (yoneda.map v)).vcomp g)) ≫
          ofPresheafHom (yoneda.map v)) htVcell).naturality u.toLoc).inv.toNatTrans.app
        w').fst ≫
      eqToHom (congrArg (fun z => (((twoFibreProductLift.{u, u + 1} p g
        (tZ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p
          ((ofPresheafHom (yoneda.map v)).vcomp g))
        ((tZ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p
          ((ofPresheafHom (yoneda.map v)).vcomp g)) ≫
          ofPresheafHom (yoneda.map v)) htVcell).app ⟨b'⟩).toFunctor.obj
        (((schemeStack W).toSchPseudofunctor.map u.toLoc).toFunctor.obj z)).fst) h.symm) := by
    intro w w' h
    cases h
    simp
  simp only [CategoricalPullback.comp_fst, Functor.comp_obj, Cat.Hom.comp_toFunctor,
    Iso.trans_hom, eqToIso.hom, Iso.symm_hom, eqToIso.inv,
    TauCeti.Stack.twoFiberProduct.map_obj_iso, TauCeti.Stack.twoFiberProduct.mapIso_hom,
    TauCeti.Stack.twoFiberProduct.map_map_fst, TauCeti.Stack.twoFiberProduct.map_map_fst',
    TauCeti.Stack.twoFiberProduct.map_obj_fst, TauCeti.Stack.twoFiberProduct.map_obj_snd,
    fwdFunctor_obj_iso_hom_fst, fwdFunctor_obj_fst, fwdFunctor_obj_snd, htVfst, htVfstExp,
    fwdA0nat_pre2,
    htLZfst, htVinv, Functor.map_comp, eqToHom_map, heqFst, heqId,
    Category.id_comp, Category.comp_id, ← Category.assoc]
  simp only [TauCeti.Stack.twoFiberProduct.comp_fst', CategoricalPullback.comp_fst]
  simp only [← Category.assoc, htLZfst, htVinv,
    TauCeti.Stack.twoFiberProduct.map_map_fst', TauCeti.Stack.twoFiberProduct.map_map_fst,
    fwdFunctor_obj_iso_hom_fst, fwdFunctor_obj_fst, fwdFunctor_obj_snd, htVfstExp, heqId,
    Category.id_comp, Category.comp_id, heqFst, eqToHom_map, Functor.map_comp,
    hmidfst,
    TauCeti.Stack.twoFiberProduct.map_obj_fst, TauCeti.Stack.twoFiberProduct.map_obj_snd]
  try rw [hmNatTrans (fwdFunctor_obj_fst p g m c v a r ha hm A₀ hA₀ e he θ hθ tZ htVcell
    hhtVcell b x)]
  try rw [htVinvTrans (fwdFunctor_obj_snd p g m c v a r ha hm A₀ hA₀ e he θ hθ tZ htVcell
    hhtVcell b x)]
  try simp only [htVinv, heqId, Category.id_comp, Category.comp_id, ← Category.assoc]
  have hA0nat2 :
      eqToHom (congrArg (fun H : (schemeStack D).toSchPseudofunctor ⟶
          X.toSchPseudofunctor => ((H.app ⟨b'⟩).toFunctor.obj
        (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u}
          (twoFibreProductLift.{u, u + 1} p ((ofPresheafHom (yoneda.map v)).vcomp g) A₀
            (ofPresheafHom (yoneda.map r)) θ) tZ u).obj x).fst))) hA₀).symm ≫
        (A₀.naturality u.toLoc).hom.toNatTrans.app x.fst =
      ((m.app ⟨b'⟩).toFunctor.map
        (((ofPresheafHom (yoneda.map a)).naturality u.toLoc).hom.toNatTrans.app x.fst)).fst ≫
      ((m.naturality u.toLoc).hom.toNatTrans.app
        (((ofPresheafHom (yoneda.map a)).app ⟨b⟩).toFunctor.obj x.fst)).fst ≫
      eqToHom (congrArg (fun H : (schemeStack D).toSchPseudofunctor ⟶
          X.toSchPseudofunctor => (((H.app ⟨b⟩) ≫
          (X.toSchPseudofunctor.map u.toLoc)).toFunctor.obj x.fst)) hA₀).symm := hA0nat
  simp only [fwdA0nat_pre2 p g m c v a r ha hm A₀ hA₀ e he θ hθ tZ htVcell hhtVcell u x]
  have htransportEq : ∀ {ι : Type (u + 1)} {F G : ι → X.toSchPseudofunctor.obj ⟨b'⟩}
      {y y' : ι} (h : y = y') (φ : ∀ z, F z ⟶ G z),
      eqToHom (congrArg F h) ≫ φ y' = φ y ≫ eqToHom (congrArg G h) := by
    intro ι F G y y' h φ
    cases h
    simp
  have hcompE : ∀ {y y' y'' : (twoFibreProductStack p g).toSchPseudofunctor.obj ⟨b'⟩} (φ : y ⟶ y') (ψ : y' ⟶ y''), (φ ≫ ψ).fst = φ.fst ≫ ψ.fst := fun φ ψ => CategoricalPullback.comp_fst φ ψ
  simp [eqToHom_trans, heqId, fwdFunctor_obj_fst, fwdFunctor_obj_snd, htVfstExp, TauCeti.Stack.twoFiberProduct.comp_fst', TauCeti.Stack.twoFiberProduct.map_map_fst', htVinv, htLZfst, heqFst, hcompE, ← Category.assoc]
  simp only [hmNatTrans (fwdFunctor_obj_fst p g m c v a r ha hm A₀ hA₀ e he θ hθ tZ htVcell hhtVcell b x), htVinvTrans (fwdFunctor_obj_snd p g m c v a r ha hm A₀ hA₀ e he θ hθ tZ htVcell hhtVcell b x), htVinv]
  simp only [fwdFunctor_obj_iso_hom_fst, Functor.map_comp, eqToHom_map, heqId,
    Category.id_comp, Category.comp_id, ← Category.assoc]
  simp [eqToHom_trans, heqId, ← Category.assoc]
  simp only [hmidfst, fwdFunctor_obj_iso_hom_fst, Functor.map_comp, eqToHom_map, heqId,
    Category.id_comp, Category.comp_id, ← Category.assoc]
  simp only [Category.assoc]
  simp [eqToHom_trans, heqId]

set_option backward.isDefEq.respectTransparency false in
/-- The comparison functor between the two test fibres over a scheme chart refined
along a scheme pullback square is natural in the test scheme. -/
@[blueprint "atlas_chart_fwd_naturality"]
theorem fwdNaturalIso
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
    ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
      let Fwd := atlasChartFwdFunctor p g m c v a r ha hm A₀ hA₀ e he θ hθ tZ htVcell hhtVcell
      let LZ := twoFibreProductLift.{u, u + 1} p ((ofPresheafHom (yoneda.map v)).vcomp g) A₀
        (ofPresheafHom (yoneda.map r)) θ
      let tV := twoFibreProductLift.{u, u + 1} p g
        (tZ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p ((ofPresheafHom (yoneda.map v)).vcomp g))
        ((tZ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p
          ((ofPresheafHom (yoneda.map v)).vcomp g)) ≫ ofPresheafHom (yoneda.map v)) htVcell
      Nonempty ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} LZ tZ u) ⋙ Fwd b' ≅
        Fwd b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} m tV u) := by
  intro b b' u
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
  let ofR : (schemeStack D).toSchPseudofunctor ⟶
      (schemeStack Z).toSchPseudofunctor := ofPresheafHom (yoneda.map r)
  let fstV := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p g
  let LZ : (schemeStack D).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p sZ :=
    twoFibreProductLift.{u, u + 1} p sZ A₀ ofR θ
  let FwdFn := atlasChartFwdFunctor p g m c v a r ha hm A₀ hA₀ e he θ hθ tZ htVcell hhtVcell
  have hsub : ∀ {T : Scheme.{u}} {c : Scheme.{u}ᵒᵖ}
      {x y : (schemeStack T).toSchPseudofunctor.obj ⟨c⟩} (φ ψ : x ⟶ y), φ = ψ := by
    intro T c x y φ ψ
    rcases φ with ⟨φ⟩
    rcases ψ with ⟨ψ⟩
    rfl
  have htVfst : ∀ (c : Scheme.{u}ᵒᵖ) (w : (schemeStack W).toSchPseudofunctor.obj ⟨c⟩),
      ((tV.app ⟨c⟩).toFunctor.obj w).fst = ((tZ.app ⟨c⟩).toFunctor.obj w).fst :=
    fun c w => rfl
  refine ⟨NatIso.ofComponents (fun x => ?_) ?_⟩
  · refine CategoricalPullback.mkIso
      (eqToIso (by simp only [Functor.comp_obj, Cat.Hom.comp_toFunctor, fwdFunctor_obj_fst, TauCeti.Stack.twoFiberProduct.map_obj_fst]; rfl) ≪≫
        (Cat.Hom.toNatIso (ofA.naturality u.toLoc)).app x.fst ≪≫
        (eqToIso (by simp only [Functor.comp_obj, Cat.Hom.comp_toFunctor, TauCeti.Stack.twoFiberProduct.map_obj_fst, fwdFunctor_obj_fst]; rfl)).symm)
      (eqToIso (by simp only [Functor.comp_obj, Cat.Hom.comp_toFunctor, fwdFunctor_obj_snd, TauCeti.Stack.twoFiberProduct.map_obj_snd]; rfl) ≪≫
        (eqToIso (by simp only [Functor.comp_obj, Cat.Hom.comp_toFunctor, TauCeti.Stack.twoFiberProduct.map_obj_snd, fwdFunctor_obj_snd])).symm)
      ?_
    apply CategoricalPullback.hom_ext
    · exact fwdNaturalIsoFst p g m c v a r ha hm A₀ hA₀ e he θ hθ tZ htVcell hhtVcell u x
    · exact hsub _ _
  · intro x y φ
    apply CategoricalPullback.hom_ext <;> exact hsub _ _

end HodgeAtoms.Stack
