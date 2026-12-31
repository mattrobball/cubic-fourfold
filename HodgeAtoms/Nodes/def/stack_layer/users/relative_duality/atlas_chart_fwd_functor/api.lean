module

public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.atlas_chart_fwd_functor
import all HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.atlas_chart_fwd_functor

public section

open CategoryTheory Bicategory AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The forward comparison preserves the test-scheme coordinate. -/
theorem fwdFunctor_obj_snd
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
    (b : Scheme.{u}ᵒᵖ)
    (x : CategoricalPullback
      ((twoFibreProductLift.{u, u + 1} p ((ofPresheafHom (yoneda.map v)).vcomp g) A₀
        (ofPresheafHom (yoneda.map r)) θ).app ⟨b⟩).toFunctor
      (tZ.app ⟨b⟩).toFunctor) :
    (((atlasChartFwdFunctor p g m c v a r ha hm A₀ hA₀ e he θ hθ tZ htVcell hhtVcell b).obj x).snd) = x.snd := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The forward comparison sends the first coordinate along `a`. -/
theorem fwdFunctor_obj_fst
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
    (b : Scheme.{u}ᵒᵖ)
    (x : CategoricalPullback
      ((twoFibreProductLift.{u, u + 1} p ((ofPresheafHom (yoneda.map v)).vcomp g) A₀
        (ofPresheafHom (yoneda.map r)) θ).app ⟨b⟩).toFunctor
      (tZ.app ⟨b⟩).toFunctor) :
    (((atlasChartFwdFunctor p g m c v a r ha hm A₀ hA₀ e he θ hθ tZ htVcell hhtVcell b).obj x).fst) =
      ((ofPresheafHom (yoneda.map a)).app ⟨b⟩).toFunctor.obj x.fst := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The first component of the transported comparison isomorphism of the forward
comparison is the first component of the original isomorphism, transported along
the identity for `A₀` and along the definitional equality of first components. -/
theorem fwdFunctor_obj_iso_hom_fst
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
    (b : Scheme.{u}ᵒᵖ)
    (x : CategoricalPullback
      ((twoFibreProductLift.{u, u + 1} p ((ofPresheafHom (yoneda.map v)).vcomp g) A₀
        (ofPresheafHom (yoneda.map r)) θ).app ⟨b⟩).toFunctor
      (tZ.app ⟨b⟩).toFunctor) :
    ((((atlasChartFwdFunctor p g m c v a r ha hm A₀ hA₀ e he θ hθ tZ htVcell hhtVcell b).obj x).iso.hom).fst =
      eqToHom (congrArg (fun y => ((m.app ⟨b⟩).toFunctor.obj y).fst)
        (fwdFunctor_obj_fst p g m c v a r ha hm A₀ hA₀ e he θ hθ tZ htVcell hhtVcell b x)) ≫
      (eqToHom (congrArg (fun F => ((F.app ⟨b⟩).toFunctor.obj x.fst)) hA₀).symm ≫ x.iso.hom.fst ≫
        eqToHom (show (((twoFibreProductLift.{u, u + 1} p g (tZ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p ((ofPresheafHom (yoneda.map v)).vcomp g)) ((tZ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p ((ofPresheafHom (yoneda.map v)).vcomp g)) ≫ ofPresheafHom (yoneda.map v)) htVcell).app ⟨b⟩).toFunctor.obj x.snd).fst = ((tZ.app ⟨b⟩).toFunctor.obj x.snd).fst from rfl).symm) ≫
      eqToHom (congrArg (fun y => (((twoFibreProductLift.{u, u + 1} p g (tZ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p ((ofPresheafHom (yoneda.map v)).vcomp g)) ((tZ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p ((ofPresheafHom (yoneda.map v)).vcomp g)) ≫ ofPresheafHom (yoneda.map v)) htVcell).app ⟨b⟩).toFunctor.obj y).fst)
        (fwdFunctor_obj_snd p g m c v a r ha hm A₀ hA₀ e he θ hθ tZ htVcell hhtVcell b x).symm)) := by
  have e1 : eqToHom (congrArg (fun y => ((m.app ⟨b⟩).toFunctor.obj y).fst)
      (fwdFunctor_obj_fst p g m c v a r ha hm A₀ hA₀ e he θ hθ tZ htVcell hhtVcell b x)) = 𝟙 _ := rfl
  have e2 : eqToHom (congrArg (fun y => (((twoFibreProductLift.{u, u + 1} p g (tZ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p ((ofPresheafHom (yoneda.map v)).vcomp g)) ((tZ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p ((ofPresheafHom (yoneda.map v)).vcomp g)) ≫ ofPresheafHom (yoneda.map v)) htVcell).app ⟨b⟩).toFunctor.obj y).fst)
      (fwdFunctor_obj_snd p g m c v a r ha hm A₀ hA₀ e he θ hθ tZ htVcell hhtVcell b x).symm) = 𝟙 _ := rfl
  rw [e1, e2]
  simp only [Category.id_comp, Category.comp_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Transport of the naturality isomorphism of `A₀` along its identity, in the
setting of the forward comparison: the first component of the naturality of
`A₀` at `y`, transported along the identity for `A₀`, is the composite of the
image under `m` of the naturality of `h_a` and the first component of the
naturality of `m`, followed by transport along the identity. -/
theorem fwdA0nat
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
    {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b')
    (y : (schemeStack D).toSchPseudofunctor.obj ⟨b⟩) :
    eqToHom (congrArg (fun H => ((H.app ⟨b'⟩).toFunctor.obj
      (((schemeStack D).toSchPseudofunctor.map u.toLoc).toFunctor.obj y))) hA₀).symm ≫
      (A₀.naturality u.toLoc).hom.toNatTrans.app y =
    ((m.app ⟨b'⟩).toFunctor.map
      (((ofPresheafHom (yoneda.map a)).naturality u.toLoc).hom.toNatTrans.app y)).fst ≫
    ((m.naturality u.toLoc).hom.toNatTrans.app
      (((ofPresheafHom (yoneda.map a)).app ⟨b⟩).toFunctor.obj y)).fst ≫
    eqToHom (congrArg (fun H : (schemeStack D).toSchPseudofunctor ⟶
        X.toSchPseudofunctor => (((H.app ⟨b⟩) ≫
        (X.toSchPseudofunctor.map u.toLoc)).toFunctor.obj y)) hA₀).symm := by
  have htransport : ∀ {F G : (schemeStack D).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
      (h : F = G),
      eqToHom (congrArg (fun H => ((H.app ⟨b'⟩).toFunctor.obj
        (((schemeStack D).toSchPseudofunctor.map u.toLoc).toFunctor.obj y))) h).symm ≫
        (F.naturality u.toLoc).hom.toNatTrans.app y =
      (G.naturality u.toLoc).hom.toNatTrans.app y ≫
      eqToHom (congrArg (fun H => (((H.app ⟨b⟩) ≫
        (X.toSchPseudofunctor.map u.toLoc)).toFunctor.obj y)) h).symm := by
    intro F G h
    subst h
    simp
  rw [htransport hA₀,
    Pseudofunctor.StrongTrans.comp_naturality_hom_app (ofPresheafHom (yoneda.map a))
      (m ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p g) u.toLoc y,
    Pseudofunctor.StrongTrans.comp_naturality_hom_app m
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p g) u.toLoc
      (((ofPresheafHom (yoneda.map a)).app ⟨b⟩).toFunctor.obj y)]
  have e1 : ((m ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p g).app ⟨b'⟩).toFunctor.map
      (((ofPresheafHom (yoneda.map a)).naturality u.toLoc).hom.toNatTrans.app y) =
    ((m.app ⟨b'⟩).toFunctor.map
      (((ofPresheafHom (yoneda.map a)).naturality u.toLoc).hom.toNatTrans.app y)).fst := rfl
  have e2 : ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p g).naturality u.toLoc).hom.toNatTrans.app
      ((m.app ⟨b⟩).toFunctor.obj
        (((ofPresheafHom (yoneda.map a)).app ⟨b⟩).toFunctor.obj y)) = 𝟙 _ := rfl
  have e3 : ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p g).app ⟨b'⟩).toFunctor.map
      ((m.naturality u.toLoc).hom.toNatTrans.app
        (((ofPresheafHom (yoneda.map a)).app ⟨b⟩).toFunctor.obj y)) =
    ((m.naturality u.toLoc).hom.toNatTrans.app
      (((ofPresheafHom (yoneda.map a)).app ⟨b⟩).toFunctor.obj y)).fst := rfl
  rw [e1, e2, e3]
  simp only [Category.assoc]
  erw [Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- Transport of the naturality isomorphism of `A₀` along its identity, with an
arbitrary preceding transport in the fibre of `X`. -/
theorem fwdA0nat_pre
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
    {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b')
    (y : (schemeStack D).toSchPseudofunctor.obj ⟨b⟩)
    {Z : X.toSchPseudofunctor.obj ⟨b'⟩}
    (q : Z = ((m.app ⟨b'⟩).toFunctor.obj
      (((ofPresheafHom (yoneda.map a)).app ⟨b'⟩).toFunctor.obj
        (((schemeStack D).toSchPseudofunctor.map u.toLoc).toFunctor.obj y))).fst) :
    (eqToHom q ≫ eqToHom (congrArg (fun H => ((H.app ⟨b'⟩).toFunctor.obj
      (((schemeStack D).toSchPseudofunctor.map u.toLoc).toFunctor.obj y))) hA₀).symm) ≫
      (A₀.naturality u.toLoc).hom.toNatTrans.app y =
    eqToHom q ≫ ((m.app ⟨b'⟩).toFunctor.map
      (((ofPresheafHom (yoneda.map a)).naturality u.toLoc).hom.toNatTrans.app y)).fst ≫
    ((m.naturality u.toLoc).hom.toNatTrans.app
      (((ofPresheafHom (yoneda.map a)).app ⟨b⟩).toFunctor.obj y)).fst ≫
    eqToHom (congrArg (fun H : (schemeStack D).toSchPseudofunctor ⟶
        X.toSchPseudofunctor => (((H.app ⟨b⟩) ≫
        (X.toSchPseudofunctor.map u.toLoc)).toFunctor.obj y)) hA₀).symm := by
  rw [Category.assoc, fwdA0nat p g m c v a r ha hm A₀ hA₀ e he θ hθ tZ htVcell hhtVcell u y]

set_option backward.isDefEq.respectTransparency false in
/-- Transport of the naturality isomorphism of `A₀` along its identity, with the
transport along the first-coordinate identity of the forward comparison
applied first. -/
theorem fwdA0nat_pre2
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
    {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b')
    (x : CategoricalPullback
      ((twoFibreProductLift.{u, u + 1} p ((ofPresheafHom (yoneda.map v)).vcomp g) A₀
        (ofPresheafHom (yoneda.map r)) θ).app ⟨b⟩).toFunctor
      (tZ.app ⟨b⟩).toFunctor) :
    (eqToHom (congrArg (fun z => ((m.app ⟨b'⟩).toFunctor.obj z).fst)
      (fwdFunctor_obj_fst p g m c v a r ha hm A₀ hA₀ e he θ hθ tZ htVcell hhtVcell b'
        (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u}
          (twoFibreProductLift.{u, u + 1} p ((ofPresheafHom (yoneda.map v)).vcomp g) A₀
            (ofPresheafHom (yoneda.map r)) θ) tZ u).obj x)))) ≫
      eqToHom (congrArg (fun H : (schemeStack D).toSchPseudofunctor ⟶
          X.toSchPseudofunctor => ((H.app ⟨b'⟩).toFunctor.obj
        (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u}
          (twoFibreProductLift.{u, u + 1} p ((ofPresheafHom (yoneda.map v)).vcomp g) A₀
            (ofPresheafHom (yoneda.map r)) θ) tZ u).obj x).fst))) hA₀).symm) ≫
      (A₀.naturality u.toLoc).hom.toNatTrans.app x.fst =
    eqToHom (congrArg (fun z => ((m.app ⟨b'⟩).toFunctor.obj z).fst)
      (fwdFunctor_obj_fst p g m c v a r ha hm A₀ hA₀ e he θ hθ tZ htVcell hhtVcell b'
        (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u}
          (twoFibreProductLift.{u, u + 1} p ((ofPresheafHom (yoneda.map v)).vcomp g) A₀
            (ofPresheafHom (yoneda.map r)) θ) tZ u).obj x)))) ≫
    (((m.app ⟨b'⟩).toFunctor.map
      (((ofPresheafHom (yoneda.map a)).naturality u.toLoc).hom.toNatTrans.app x.fst)).fst) ≫
    ((m.naturality u.toLoc).hom.toNatTrans.app
      (((ofPresheafHom (yoneda.map a)).app ⟨b⟩).toFunctor.obj x.fst)).fst ≫
    eqToHom (congrArg (fun H : (schemeStack D).toSchPseudofunctor ⟶
        X.toSchPseudofunctor => (((H.app ⟨b⟩) ≫
        (X.toSchPseudofunctor.map u.toLoc)).toFunctor.obj x.fst)) hA₀).symm := by
  rw [Category.assoc]
  exact congrArg _ (fwdA0nat p g m c v a r ha hm A₀ hA₀ e he θ hθ tZ htVcell hhtVcell u x.fst)

end HodgeAtoms.Stack
