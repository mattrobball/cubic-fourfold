module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm

import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition_public.mapNatTransHomOfStrongTransIso
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.atlas_chart_pullback_space_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_change_of_base_space_comparison

public section

open CategoryTheory Bicategory AlgebraicGeometry Limits TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- For an arbitrary refinement map, a test fibre of the refined chart is a test fibre of
the original atlas. Under this identification the projection factors through the scheme
pullback of the refinement, also after evaluation on any scheme point. -/
@[blueprint "def.stack_layer.users.relative_duality.atlas_chart_lift_factorization"]
theorem atlas_chart_lift_factorization
    {X S : StackInGroupoids.{u}} (p : StackInGroupoids.Hom X S)
    (V : SmoothAtlas S.toSchPseudofunctor)
    (A : SmoothAtlas (twoFibreProductStack p V.map).toSchPseudofunctor)
    {T : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack T) S)
    (Z : Scheme.{u}) (q : Z ⟶ T)
    (v : Z ⟶ V.U)
    (η : ofPresheafHom (yoneda.map v) ≫ V.map ≅
      ofPresheafHom (yoneda.map q) ≫ t)
    {A'U : Scheme.{u}} (a : A'U ⟶ A.U) (r : A'U ⟶ Z)
    (hPull : IsPullback a r
      ((⟨twoFibreProductStack p V.map,
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p V.map⟩ : StackOver V.U).atlasStr A) v)
    (hAmapSnd : A.map ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p V.map =
      Pseudofunctor.ofPresheafMap (yoneda.map
        ((⟨twoFibreProductStack p V.map,
          TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p V.map⟩ : StackOver V.U).atlasStr A)))
    (A₀ : (schemeStack A'U).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (hA₀ : A₀ = ofPresheafHom (yoneda.map a) ≫
      (A.map ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p V.map))
    (B₀ : (schemeStack A'U).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor)
    (hB₀ : B₀ = ofPresheafHom (yoneda.map (r ≫ q)))
    (hPullIso :
      (ofPresheafHom (yoneda.map a) ≫ ofPresheafHom (yoneda.map
        ((⟨twoFibreProductStack p V.map,
          TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p V.map⟩ : StackOver V.U).atlasStr A))) ≅
        (ofPresheafHom (yoneda.map r) ≫ ofPresheafHom (yoneda.map v)))
    (_hPullIso : hPullIso = Pseudofunctor.ofPresheafMapCompIsoOfEq
      ((yoneda.map_comp a
        ((⟨twoFibreProductStack p V.map,
          TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p V.map⟩ : StackOver V.U).atlasStr A)).symm.trans
        ((congrArg yoneda.map hPull.w).trans (yoneda.map_comp r v))))
    (hRq : ofPresheafHom (yoneda.map r) ≫ ofPresheafHom (yoneda.map q) ≅
      ofPresheafHom (yoneda.map (r ≫ q)))
    (θ₀ : A₀ ≫ p ≅ B₀ ≫ t)
    (_hθ₀ : θ₀ = (by
      let Amap : (schemeStack A.U).toSchPseudofunctor ⟶
          (twoFibreProductStack p V.map).toSchPseudofunctor := A.map
      let Fst : TauCeti.Stack.twoFiberProduct.{u + 1, u} p V.map ⟶ X.toSchPseudofunctor :=
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p V.map
      let Snd : TauCeti.Stack.twoFiberProduct.{u + 1, u} p V.map ⟶
          (schemeStack V.U).toSchPseudofunctor :=
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p V.map
      let ofA : (schemeStack A'U).toSchPseudofunctor ⟶ (schemeStack A.U).toSchPseudofunctor :=
        ofPresheafHom (yoneda.map a)
      let ofAtlas : (schemeStack A.U).toSchPseudofunctor ⟶
          (schemeStack V.U).toSchPseudofunctor :=
        ofPresheafHom (yoneda.map
          ((⟨twoFibreProductStack p V.map,
            TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p V.map⟩ : StackOver V.U).atlasStr A))
      let ofR : (schemeStack A'U).toSchPseudofunctor ⟶ (schemeStack Z).toSchPseudofunctor :=
        ofPresheafHom (yoneda.map r)
      let ofV : (schemeStack Z).toSchPseudofunctor ⟶ (schemeStack V.U).toSchPseudofunctor :=
        ofPresheafHom (yoneda.map v)
      let ofQ : (schemeStack Z).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor :=
        ofPresheafHom (yoneda.map q)
      calc A₀ ≫ p
          ≅ (ofA ≫ (Amap ≫ Fst)) ≫ p :=
            eqToIso (congrArg (· ≫ p) hA₀)
        _ ≅ ofA ≫ ((Amap ≫ Fst) ≫ p) := α_ ofA (Amap ≫ Fst) p
        _ ≅ ofA ≫ (Amap ≫ (Fst ≫ p)) := whiskerLeftIso ofA (α_ Amap Fst p)
        _ ≅ ofA ≫ (Amap ≫ (Snd ≫ V.map)) :=
          whiskerLeftIso ofA (whiskerLeftIso Amap (twoFibreProductComm.{u, u + 1} p V.map))
        _ ≅ ofA ≫ ((Amap ≫ Snd) ≫ V.map) :=
          whiskerLeftIso ofA (α_ Amap Snd V.map).symm
        _ ≅ ofA ≫ (ofAtlas ≫ V.map) :=
          whiskerLeftIso ofA (whiskerRightIso (eqToIso hAmapSnd) V.map)
        _ ≅ (ofA ≫ ofAtlas) ≫ V.map := (α_ ofA ofAtlas V.map).symm
        _ ≅ (ofR ≫ ofV) ≫ V.map := whiskerRightIso hPullIso V.map
        _ ≅ ofR ≫ (ofV ≫ V.map) := α_ ofR ofV V.map
        _ ≅ ofR ≫ (ofQ ≫ t) := whiskerLeftIso ofR η
        _ ≅ (ofR ≫ ofQ) ≫ t := (α_ ofR ofQ t).symm
        _ ≅ ofPresheafHom (yoneda.map (r ≫ q)) ≫ t := whiskerRightIso hRq t
        _ ≅ B₀ ≫ t :=
          eqToIso (congrArg (· ≫ t) hB₀).symm)) :
    ∀ (T' : Scheme.{u})
    (t' : (schemeStack T').toSchPseudofunctor ⟶
      (twoFibreProductStack p t).toSchPseudofunctor)
    (R : SpaceRep (twoFibreProductLift p t A₀ B₀ θ₀) t'),
    ∃ (b : T' ⟶ T)
      (tW : (schemeStack (pullback q b)).toSchPseudofunctor ⟶
        (twoFibreProductStack p V.map).toSchPseudofunctor)
      (RW : SpaceRep A.map tW) (e : RW.space ≅ R.space),
      Nonempty (ofPresheafHom (yoneda.map b) ≅
        t' ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p t) ∧
      e.hom ≫ R.toBase = RW.toBase ≫ yoneda.map (pullback.snd q b) ∧
      ∀ {U : Scheme.{u}} (aU : yoneda.obj U ⟶ RW.space),
        yoneda.preimage ((aU ≫ e.hom) ≫ R.toBase) =
          yoneda.preimage (aU ≫ RW.toBase) ≫ pullback.snd q b := by
  intro T' t' R
  let Amap : (schemeStack A.U).toSchPseudofunctor ⟶
      (twoFibreProductStack p V.map).toSchPseudofunctor := A.map
  let Fst := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p V.map
  let Snd := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p V.map
  let c := (⟨twoFibreProductStack p V.map, Snd⟩ : StackOver V.U).atlasStr A
  let ofA : (schemeStack A'U).toSchPseudofunctor ⟶
      (schemeStack A.U).toSchPseudofunctor := ofPresheafHom (yoneda.map a)
  let ofAtlas : (schemeStack A.U).toSchPseudofunctor ⟶
      (schemeStack V.U).toSchPseudofunctor := ofPresheafHom (yoneda.map c)
  let ofR : (schemeStack A'U).toSchPseudofunctor ⟶
      (schemeStack Z).toSchPseudofunctor := ofPresheafHom (yoneda.map r)
  let ofV : (schemeStack Z).toSchPseudofunctor ⟶
      (schemeStack V.U).toSchPseudofunctor := ofPresheafHom (yoneda.map v)
  let ofQ : (schemeStack Z).toSchPseudofunctor ⟶
      (schemeStack T).toSchPseudofunctor := ofPresheafHom (yoneda.map q)
  let s : (schemeStack Z).toSchPseudofunctor ⟶ S.toSchPseudofunctor := ofV ≫ V.map
  let θZ : A₀ ≫ p ≅ ofR ≫ s :=
    calc A₀ ≫ p
        ≅ (ofA ≫ (Amap ≫ Fst)) ≫ p := eqToIso (congrArg (· ≫ p) hA₀)
      _ ≅ ofA ≫ ((Amap ≫ Fst) ≫ p) := α_ ofA (Amap ≫ Fst) p
      _ ≅ ofA ≫ (Amap ≫ (Fst ≫ p)) := whiskerLeftIso ofA (α_ Amap Fst p)
      _ ≅ ofA ≫ (Amap ≫ (Snd ≫ V.map)) :=
        whiskerLeftIso ofA (whiskerLeftIso Amap (twoFibreProductComm.{u, u + 1} p V.map))
      _ ≅ ofA ≫ ((Amap ≫ Snd) ≫ V.map) := whiskerLeftIso ofA (α_ Amap Snd V.map).symm
      _ ≅ ofA ≫ (ofAtlas ≫ V.map) :=
        whiskerLeftIso ofA (whiskerRightIso (eqToIso hAmapSnd) V.map)
      _ ≅ (ofA ≫ ofAtlas) ≫ V.map := (α_ ofA ofAtlas V.map).symm
      _ ≅ (ofR ≫ ofV) ≫ V.map := whiskerRightIso hPullIso V.map
      _ ≅ ofR ≫ (ofV ≫ V.map) := α_ ofR ofV V.map
  have hθ :
      θ₀ = (calc A₀ ≫ p
          ≅ ofR ≫ s := θZ
        _ ≅ ofR ≫ (ofQ ≫ t) := whiskerLeftIso ofR η
        _ ≅ (ofR ≫ ofQ) ≫ t := (α_ ofR ofQ t).symm
        _ ≅ ofPresheafHom (yoneda.map (r ≫ q)) ≫ t := whiskerRightIso hRq t
        _ ≅ B₀ ≫ t := (eqToIso (congrArg (· ≫ t) hB₀)).symm) :=
    _hθ₀
  let tBase : (schemeStack T').toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor :=
    t' ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p t
  let b : T' ⟶ T := yoneda.preimage (homOfStrongTrans tBase)
  have hb : ofPresheafHom (yoneda.map b) ≅ tBase := by
    rw [show yoneda.map b = homOfStrongTrans tBase from yoneda.map_preimage _]
    exact mapNatTransHomOfStrongTransIso tBase
  obtain ⟨tZ, RZ, eZ, heZ⟩ :=
    chart_fibre_change_of_base_space_comparison p t s q η A₀ r θZ B₀ hB₀ hRq θ₀ hθ t' b hb R
  obtain ⟨tW, RW, eW, heW⟩ :=
    atlas_chart_pullback_space_comparison p V.map Amap c v a r hPull hAmapSnd A₀ hA₀
      hPullIso _hPullIso θZ rfl tZ RZ
  let W := pullback q b
  let w : W ⟶ T' := pullback.snd q b
  let e := eW ≪≫ eZ
  have he : e.hom ≫ R.toBase = RW.toBase ≫ yoneda.map w := by
    change (eW.hom ≫ eZ.hom) ≫ R.toBase = _
    rw [Category.assoc, heZ, ← Category.assoc]
    exact congrArg (fun f : RW.space ⟶ yoneda.obj W => f ≫ yoneda.map w) heW
  refine ⟨b, tW, RW, e, ⟨hb⟩, he, ?_⟩
  intro U aU
  apply yoneda.map_injective
  simp only [Functor.map_preimage, Functor.map_comp]
  change (aU ≫ e.hom) ≫ R.toBase = (aU ≫ RW.toBase) ≫ yoneda.map w
  simp only [Category.assoc, he]

end HodgeAtoms.Stack
