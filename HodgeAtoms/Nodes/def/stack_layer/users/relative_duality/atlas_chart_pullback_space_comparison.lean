module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.atlas_chart_fwd_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.atlas_chart_fwd_naturality

public section

open CategoryTheory Bicategory AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Refining a scheme chart along a scheme map identifies its test fibres over
the refined base with test fibres of the original chart. -/
@[blueprint "atlas_chart_pullback_space_comparison"]
theorem atlas_chart_pullback_space_comparison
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
    (θ : A₀ ≫ p ≅ ofPresheafHom (yoneda.map r) ≫ (ofPresheafHom (yoneda.map v) ≫ g))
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
    (RZ : SpaceRep (twoFibreProductLift.{u, u + 1} p ((ofPresheafHom (yoneda.map v)).vcomp g)
      A₀ (ofPresheafHom (yoneda.map r)) θ) tZ) :
    ∃ (tV : (schemeStack W).toSchPseudofunctor ⟶ (twoFibreProductStack p g).toSchPseudofunctor)
      (RV : SpaceRep m tV) (i : RV.space ≅ RZ.space),
      i.hom ≫ RZ.toBase = RV.toBase := by
  let ofV : (schemeStack Z).toSchPseudofunctor ⟶
      (schemeStack V).toSchPseudofunctor := ofPresheafHom (yoneda.map v)
  let sZ : (schemeStack Z).toSchPseudofunctor ⟶ S.toSchPseudofunctor := ofV.vcomp g
  let fstZ := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p sZ
  let sndZ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p sZ
  let htVcell : (tZ ≫ fstZ) ≫ p ≅ ((tZ ≫ sndZ) ≫ ofV) ≫ g := by
    exact (α_ tZ fstZ p) ≪≫
      whiskerLeftIso tZ (twoFibreProductComm.{u, u + 1} p sZ) ≪≫
      whiskerLeftIso tZ (α_ sndZ ofV g).symm ≪≫
      (α_ tZ (sndZ ≫ ofV) g).symm ≪≫
      whiskerRightIso (α_ tZ sndZ ofV).symm g
  let tV : (schemeStack W).toSchPseudofunctor ⟶
      (twoFibreProductStack p g).toSchPseudofunctor :=
    twoFibreProductLift.{u, u + 1} p g (tZ ≫ fstZ) ((tZ ≫ sndZ) ≫ ofV) htVcell
  let Fwd := atlasChartFwdFunctor p g m c v a r ha hm A₀ hA₀ e he θ hθ tZ htVcell (by rfl)
  have hFwdEquiv := fwdFunctor_isEquivalence p g m c v a r ha hm A₀ hA₀ e he θ hθ tZ htVcell (by rfl)
  let hFwdNat {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') :=
    Classical.choice (fwdNaturalIso p g m c v a r ha hm A₀ hA₀ e he θ hθ tZ htVcell (by rfl) u)
  let RV : SpaceRep m tV :=
    { space := RZ.space
      isAlgebraicSpace := RZ.isAlgebraicSpace
      equiv := fun b => RZ.equiv b ⋙ Fwd b
      isEquivalence := fun b => by
        haveI := RZ.isEquivalence b
        haveI := hFwdEquiv b
        infer_instance
      naturality := by
        intro b b' u
        exact Functor.isoWhiskerRight (RZ.naturality u) (Fwd b') ≪≫ Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft (RZ.equiv b) (hFwdNat u) ≪≫ (Functor.associator _ _ _).symm }
  refine ⟨tV, RV, Iso.refl _, ?_⟩
  rw [Iso.refl_hom, Category.id_comp]
  ext b x
  change RZ.toBase.app b x = RV.toBase.app b x
  rw [SpaceRep.toBase_app RZ, SpaceRep.toBase_app RV, SpaceRep.objOf_eq RZ, SpaceRep.objOf_eq RV]
  simp only [RV, Functor.comp_obj, Fwd, fwdFunctor_obj_snd]

end HodgeAtoms.Stack
