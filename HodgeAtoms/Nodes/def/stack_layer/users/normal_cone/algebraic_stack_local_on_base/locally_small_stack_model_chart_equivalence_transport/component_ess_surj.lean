module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_unlift_strong_trans
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm

import StacksFrontier.CategoryTheory.TwoFibreProduct.Functoriality
import StacksFrontier.CategoryTheory.TwoFibreProduct.InducedFunctor

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Limits
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

private lemma eqToHom_strongTrans_app
    {F G : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{v, w}}
    {η θ : F ⟶ G} (h : η = θ) (b : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : F.obj b) :
    ((eqToHom h).as.app b).toNatTrans.app x =
      eqToHom (congrArg (fun τ : F ⟶ G => (τ.app b).toFunctor.obj x) h) := by
  subst h
  rfl

/-- Step of `locally_small_stack_model_chart_equivalence_transport`: the component at a scheme
`S` of the strong transformation `c : (A i).toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct
π' (v i)` into the 2-fibre product is essentially surjective. The original compatibility cell is
`θ i : a i ≫ π ≅ b i ≫ liftStrongTrans (v i)`, and the equivalence is equipped with
`he : e.hom ≫ π ≅ liftStrongTrans π'`. Downing gives `a' := unliftStrongTrans (a i ≫ e.inv)` and
`b' := unliftStrongTrans (b i)`; their compatibility cell `θ' : a' ≫ π' ≅ b' ≫ v i` is the one
induced by `θ i`, `he`, and the unit, counit, and lift/unlift coherence isomorphisms of `e`. The
map `c` has projection isomorphisms and the coherence they induce with `θ'`. -/
@[blueprint "locally_small_stack_model_chart_equivalence_transport_component_ess_surj"]
theorem locallySmallModelChartEquivalenceTransportComponentEssSurj
    {X : StackInGroupoids.{u}} {I : Type u} (V : I → Scheme.{u})
    (v : ∀ i, StackInGroupoids.Hom (schemeStack (V i)) X)
    (E : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{u + 1, u + 1})
    (π : E ⟶ X.toSchPseudofunctor.comp catULift.{u + 1})
    (A : I → StackInGroupoids.{u})
    (a : ∀ i, (A i).toSchPseudofunctor.comp catULift.{u + 1} ⟶ E)
    (b : ∀ i, (A i).toSchPseudofunctor.comp catULift.{u + 1} ⟶
      (schemeStack (V i)).toSchPseudofunctor.comp catULift.{u + 1})
    (θ : ∀ i, a i ≫ π ≅ b i ≫ liftStrongTrans (v i))
    (hcart : ∀ (i : I) (S : Scheme.{u}),
      ((CategoryTheory.Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
        (π.app ⟨op S⟩).toFunctor ((liftStrongTrans (v i)).app ⟨op S⟩).toFunctor
        (((A i).toSchPseudofunctor.comp catULift.{u + 1}).obj ⟨op S⟩)).obj
        ({ fst := ((a i).app ⟨op S⟩).toFunctor
           snd := ((b i).app ⟨op S⟩).toFunctor
           iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (θ i) ⟨op S⟩) } :
          CategoryTheory.Limits.CategoricalPullback.CatCommSqOver
            (π.app ⟨op S⟩).toFunctor ((liftStrongTrans (v i)).app ⟨op S⟩).toFunctor
            (((A i).toSchPseudofunctor.comp catULift.{u + 1}).obj ⟨op S⟩))).IsEquivalence)
    (E' : StackInGroupoids.{u}) (π' : StackInGroupoids.Hom E' X)
    (e : Bicategory.Equivalence (E'.toSchPseudofunctor.comp catULift.{u + 1}) E)
    (he : e.hom ≫ π ≅ liftStrongTrans π')
    (i : I) (S : Scheme.{u})
    (a' : (A i).toSchPseudofunctor ⟶ E'.toSchPseudofunctor)
    (ha' : a' = unliftStrongTrans (a i ≫ e.inv))
    (b' : (A i).toSchPseudofunctor ⟶ (schemeStack (V i)).toSchPseudofunctor)
    (hb' : b' = unliftStrongTrans (b i))
    (ψ : (a i ≫ e.inv) ≫ liftStrongTrans π' ≅ b i ≫ liftStrongTrans (v i))
    (hψ : ψ =
      whiskerLeftIso (a i ≫ e.inv) he.symm ≪≫
        α_ (a i) e.inv (e.hom ≫ π) ≪≫
        whiskerLeftIso (a i) (α_ e.inv e.hom π).symm ≪≫
        whiskerLeftIso (a i) (whiskerRightIso e.counit π) ≪≫
        whiskerLeftIso (a i) (λ_ π) ≪≫
        θ i)
    (hdownA : unliftStrongTrans ((a i ≫ e.inv) ≫ liftStrongTrans π') = a' ≫ π')
    (hdownB : unliftStrongTrans (b i ≫ liftStrongTrans (v i)) = b' ≫ v i)
    (θ' : a' ≫ π' ≅ b' ≫ v i)
    (htransport : θ' =
      (eqToIso hdownA).symm ≪≫
        unliftStrongTransIso ψ ≪≫ eqToIso hdownB)
    (c : (A i).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} π' (v i))
    (e₁ : c ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} π' (v i) ≅ a')
    (e₂ : c ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π' (v i) ≅ b')
    (hCoherence : e₁.hom ▷ π' ≫ θ'.hom =
      (α_ c (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} π' (v i)) π').hom ≫
        c ◁ (twoFibreProductComm π' (v i)).hom ≫
          (α_ c (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π' (v i)) (v i)).inv ≫
            e₂.hom ▷ v i)
    : (c.app ⟨op S⟩).toFunctor.EssSurj := by
  set_option backward.isDefEq.respectTransparency false in
  subst ha' hb' hψ htransport
  let bS : LocallyDiscrete Scheme.{u}ᵒᵖ := ⟨op S⟩
  let ecounit : (e.inv.app bS).toFunctor ⋙ (e.hom.app bS).toFunctor ≅ 𝟭 (E.obj bS) :=
    Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e.counit bS)
  let eS : CategoryTheory.Equivalence
      ((E'.toSchPseudofunctor.comp catULift.{u + 1}).obj bS) (E.obj bS) :=
    CategoryTheory.Equivalence.mk (e.hom.app bS).toFunctor (e.inv.app bS).toFunctor
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e.unit bS)) ecounit
  let eE : CategoryTheory.Equivalence (E'.toSchPseudofunctor.obj bS) (E.obj bS) :=
    (ULiftHom.equiv (C := E'.toSchPseudofunctor.obj bS)).trans eS
  let eV : CategoryTheory.Equivalence ((schemeStack (V i)).toSchPseudofunctor.obj bS)
      (((schemeStack (V i)).toSchPseudofunctor.comp catULift.{u + 1}).obj bS) :=
    ULiftHom.equiv
  let eX : CategoryTheory.Equivalence (X.toSchPseudofunctor.obj bS)
      ((X.toSchPseudofunctor.comp catULift.{u + 1}).obj bS) :=
    ULiftHom.equiv
  let α : eE.functor ⋙ (π.app bS).toFunctor ≅ (π'.app bS).toFunctor ⋙ eX.functor :=
    NatIso.ofComponents
      (fun y => (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp he bS)).app (ULiftHom.objUp.{u + 1, u + 1} y))
      (fun {y₁ y₂} g =>
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp he bS)).hom.naturality (ULift.up g))
  let β : eV.functor ⋙ ((liftStrongTrans (v i)).app bS).toFunctor ≅
      ((v i).app bS).toFunctor ⋙ eX.functor :=
    NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by
      simp only [Functor.comp_map, Iso.refl_hom, Category.comp_id, Category.id_comp]
      rfl)
  let Φ := Stacks.CategoryTheory.Limits.CategoricalPullback.map (π'.app bS).toFunctor ((v i).app bS).toFunctor
    eE.functor eV.functor eX.functor (π.app bS).toFunctor
    ((liftStrongTrans (v i)).app bS).toFunctor β α.symm
  have hΦ : Φ.IsEquivalence := by
    have := eE.isEquivalence_functor
    have := eV.isEquivalence_functor
    have := eX.isEquivalence_functor
    exact Stacks.CategoryTheory.induced_isEquivalence_of_isEquivalence eE.functor eV.functor eX.functor β α.symm
  let K := (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
      (π.app bS).toFunctor ((liftStrongTrans (v i)).app bS).toFunctor
      (((A i).toSchPseudofunctor.comp catULift.{u + 1}).obj bS)).obj
      ({ fst := ((a i).app bS).toFunctor
         snd := ((b i).app bS).toFunctor
         iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (θ i) bS) } :
        CategoricalPullback.CatCommSqOver
          (π.app bS).toFunctor ((liftStrongTrans (v i)).app bS).toFunctor
          (((A i).toSchPseudofunctor.comp catULift.{u + 1}).obj bS))
  have hK : K.IsEquivalence := hcart i S
  let e₁S := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e₁ bS)
  let e₂S := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e₂ bS)
  have hnatIso : (c.app bS).toFunctor ⋙ Φ ≅ ULiftHom.up ⋙ K := by
    refine NatIso.ofComponents (fun x => ?_) (fun {x y} g => ?_)
    · refine CategoricalPullback.mkIso
        ((e.hom.app bS).toFunctor.mapIso (ULiftHom.up.mapIso (e₁S.app x)) ≪≫
          ecounit.app (((a i).app bS).toFunctor.obj (ULiftHom.objUp.{u + 1, u + 1} x)))
        (ULiftHom.up.mapIso (e₂S.app x)) ?_
      have hcoh := congrArg (fun τ => τ.toNatTrans.app x)
        (congrArg (fun m => m.as.app bS) hCoherence)
      have hθ'_app :
          (((eqToIso hdownA).symm ≪≫
              unliftStrongTransIso
                (whiskerLeftIso (a i ≫ e.inv) he.symm ≪≫
                  α_ (a i) e.inv (e.hom ≫ π) ≪≫
                  whiskerLeftIso (a i) (α_ e.inv e.hom π).symm ≪≫
                  whiskerLeftIso (a i) (whiskerRightIso e.counit π) ≪≫
                  whiskerLeftIso (a i) (λ_ π) ≪≫ θ i) ≪≫
              eqToIso hdownB).hom.as.app bS).toNatTrans.app x =
          (((he.inv.as.app bS).toNatTrans.app (((e.inv.app bS).toFunctor.obj
              (((a i).app bS).toFunctor.obj (ULiftHom.objUp.{u + 1, u + 1} x))))).down ≫
            (((π.app bS).toFunctor.map ((e.counit.hom.as.app bS).toNatTrans.app
              (((a i).app bS).toFunctor.obj (ULiftHom.objUp.{u + 1, u + 1} x)))).down ≫
            (((θ i).hom.as.app bS).toNatTrans.app (ULiftHom.objUp.{u + 1, u + 1} x)).down)) := by
        simp only [Iso.trans_hom, Iso.symm_hom, Pseudofunctor.StrongTrans.homCategory_comp_as_app,
          Cat.Hom₂.comp_app]
        have heqL : ((eqToIso hdownA).inv.as.app bS).toNatTrans.app x = 𝟙 _ :=
          (eqToHom_strongTrans_app hdownA.symm bS x).trans (eqToHom_refl _ _)
        have heqR : ((eqToIso hdownB).hom.as.app bS).toNatTrans.app x = 𝟙 _ :=
          (eqToHom_strongTrans_app hdownB bS x).trans (eqToHom_refl _ _)
        rw [heqL, heqR, Category.id_comp, Category.comp_id, unliftStrongTransIso_hom_app]
        simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
          Pseudofunctor.StrongTrans.homCategory_comp_as_app,
          Pseudofunctor.StrongTrans.whiskerLeft_as_app,
          Pseudofunctor.StrongTrans.whiskerRight_as_app,
          Pseudofunctor.StrongTrans.associator_hom_as_app,
          Pseudofunctor.StrongTrans.associator_inv_as_app,
          Pseudofunctor.StrongTrans.leftUnitor_hom_as_app,
          Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
          Cat.associator_hom_app, Cat.associator_inv_app, Cat.leftUnitor_hom_app,
          eqToHom_refl]
        simp only [Pseudofunctor.StrongTrans.comp_app,
          Cat.Hom.comp_toFunctor, Cat.Hom.id_toFunctor, Functor.comp_obj, Functor.id_obj,
          Category.id_comp]
        have hid : 𝟙 ((π.app bS).toFunctor.obj (((a i).app bS).toFunctor.obj x)) ≫
            ((θ i).hom.as.app bS).toNatTrans.app x =
            ((θ i).hom.as.app bS).toNatTrans.app x := Category.id_comp _
        rw [hid]
        rfl
      have hcoh' :
          (π'.app bS).toFunctor.map (e₁S.hom.app x) ≫
            (((he.inv.as.app bS).toNatTrans.app (((e.inv.app bS).toFunctor.obj
              (((a i).app bS).toFunctor.obj (ULiftHom.objUp.{u + 1, u + 1} x))))).down ≫
            (((π.app bS).toFunctor.map ((e.counit.hom.as.app bS).toNatTrans.app
              (((a i).app bS).toFunctor.obj (ULiftHom.objUp.{u + 1, u + 1} x)))).down ≫
            (((θ i).hom.as.app bS).toNatTrans.app (ULiftHom.objUp.{u + 1, u + 1} x)).down)) =
          ((c.app bS).toFunctor.obj x).iso.hom ≫ ((v i).app bS).toFunctor.map (e₂S.hom.app x) := by
        simp only [hθ'_app, Pseudofunctor.StrongTrans.homCategory_comp_as_app,
          Pseudofunctor.StrongTrans.whiskerLeft_as_app,
          Pseudofunctor.StrongTrans.whiskerRight_as_app,
          Pseudofunctor.StrongTrans.associator_hom_as_app,
          Pseudofunctor.StrongTrans.associator_inv_as_app,
          Pseudofunctor.StrongTrans.isoMk_hom_as_app,
          Cat.Hom.isoMk_hom, Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
          Cat.associator_hom_app, Cat.associator_inv_app, eqToHom_refl,
          twoFibreProductComm, TauCeti.Stack.twoFiberProduct.iso] at hcoh
        simp only [Pseudofunctor.StrongTrans.comp_app, Cat.Hom.comp_toFunctor,
          Functor.comp_obj, NatTrans.toCatHom₂, NatIso.ofComponents_hom_app,
          Category.id_comp] at hcoh
        simpa only [e₁S, e₂S, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom] using hcoh
      simp only [Functor.comp_obj, Φ, K, Stacks.CategoryTheory.Limits.CategoricalPullback.map_obj_iso_hom,
        CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback,
        Iso.trans_hom, Iso.symm_inv, Functor.mapIso_hom, Functor.map_comp,
        Category.assoc, ecounit, α, β, eX, Iso.app_hom,
        NatIso.ofComponents_hom_app, NatIso.ofComponents_inv_app, Iso.refl_inv,
        Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
      have hα_nat :
          (π.app bS).toFunctor.map ((e.hom.app bS).toFunctor.map (ULift.up (e₁S.hom.app x))) ≫
            (he.hom.as.app bS).toNatTrans.app (((e.inv.app bS).toFunctor.obj
              (((a i).app bS).toFunctor.obj (ULiftHom.objUp.{u + 1, u + 1} x)))) =
          (he.hom.as.app bS).toNatTrans.app (ULiftHom.objUp.{u + 1, u + 1} ((c.app bS).toFunctor.obj x).fst) ≫
            ULift.up ((π'.app bS).toFunctor.map (e₁S.hom.app x)) := by
        exact (he.hom.as.app bS).toNatTrans.naturality (ULift.up (e₁S.hom.app x))
      have he0_inv :
          (he.hom.as.app bS).toNatTrans.app (((e.inv.app bS).toFunctor.obj
            (((a i).app bS).toFunctor.obj (ULiftHom.objUp.{u + 1, u + 1} x)))) ≫
          (he.inv.as.app bS).toNatTrans.app (((e.inv.app bS).toFunctor.obj
            (((a i).app bS).toFunctor.obj (ULiftHom.objUp.{u + 1, u + 1} x)))) =
          𝟙 ((π.app bS).toFunctor.obj ((e.hom.app bS).toFunctor.obj
            (((e.inv.app bS).toFunctor.obj (((a i).app bS).toFunctor.obj (ULiftHom.objUp.{u + 1, u + 1} x)))))) := by
        simpa only [Pseudofunctor.StrongTrans.homCategory_comp_as_app,
          Pseudofunctor.StrongTrans.homCategory_id_as_app,
          Pseudofunctor.StrongTrans.comp_app, Cat.Hom.comp_toFunctor, Functor.comp_obj,
          Cat.Hom₂.comp_app, Cat.Hom₂.id_app] using
          congrArg (fun τ => τ.toNatTrans.app
              (((e.inv.app bS).toFunctor.obj (((a i).app bS).toFunctor.obj (ULiftHom.objUp.{u + 1, u + 1} x)))))
            (congrArg (fun m => m.as.app bS) he.hom_inv_id)
      have hup :
          ULift.up ((π'.app bS).toFunctor.map (e₁S.hom.app x)) ≫
            (he.inv.as.app bS).toNatTrans.app (((e.inv.app bS).toFunctor.obj
              (((a i).app bS).toFunctor.obj (ULiftHom.objUp.{u + 1, u + 1} x)))) ≫
            (π.app bS).toFunctor.map ((e.counit.hom.as.app bS).toNatTrans.app
              (((a i).app bS).toFunctor.obj (ULiftHom.objUp.{u + 1, u + 1} x))) ≫
            ((θ i).hom.as.app bS).toNatTrans.app (ULiftHom.objUp.{u + 1, u + 1} x) =
          ULift.up ((c.app bS).toFunctor.obj x).iso.hom ≫
            ULift.up (((v i).app bS).toFunctor.map (e₂S.hom.app x)) :=
        congrArg ULift.up hcoh'
      calc
        (π.app bS).toFunctor.map ((e.hom.app bS).toFunctor.map (ULift.up (e₁S.hom.app x))) ≫
            (π.app bS).toFunctor.map ((e.counit.hom.as.app bS).toNatTrans.app
              (((a i).app bS).toFunctor.obj (ULiftHom.objUp.{u + 1, u + 1} x))) ≫
            ((θ i).hom.as.app bS).toNatTrans.app (ULiftHom.objUp.{u + 1, u + 1} x)
            = ((he.hom.as.app bS).toNatTrans.app (ULiftHom.objUp.{u + 1, u + 1} ((c.app bS).toFunctor.obj x).fst) ≫
                ULift.up ((π'.app bS).toFunctor.map (e₁S.hom.app x)) ≫
                (he.inv.as.app bS).toNatTrans.app (((e.inv.app bS).toFunctor.obj
                  (((a i).app bS).toFunctor.obj (ULiftHom.objUp.{u + 1, u + 1} x))))) ≫
              (π.app bS).toFunctor.map ((e.counit.hom.as.app bS).toNatTrans.app
                (((a i).app bS).toFunctor.obj (ULiftHom.objUp.{u + 1, u + 1} x))) ≫
              ((θ i).hom.as.app bS).toNatTrans.app (ULiftHom.objUp.{u + 1, u + 1} x) := by
              congr 1
              rw [← Category.assoc, ← hα_nat, Category.assoc, he0_inv]
              exact (Category.comp_id _).symm
        _ = (he.hom.as.app bS).toNatTrans.app (ULiftHom.objUp.{u + 1, u + 1} ((c.app bS).toFunctor.obj x).fst) ≫
              (ULift.up ((π'.app bS).toFunctor.map (e₁S.hom.app x)) ≫
                (he.inv.as.app bS).toNatTrans.app (((e.inv.app bS).toFunctor.obj
                  (((a i).app bS).toFunctor.obj (ULiftHom.objUp.{u + 1, u + 1} x)))) ≫
                (π.app bS).toFunctor.map ((e.counit.hom.as.app bS).toNatTrans.app
                  (((a i).app bS).toFunctor.obj (ULiftHom.objUp.{u + 1, u + 1} x))) ≫
                ((θ i).hom.as.app bS).toNatTrans.app (ULiftHom.objUp.{u + 1, u + 1} x)) := by
              simp only [Category.assoc]
        _ = (he.hom.as.app bS).toNatTrans.app (ULiftHom.objUp.{u + 1, u + 1} ((c.app bS).toFunctor.obj x).fst) ≫
              (ULift.up ((c.app bS).toFunctor.obj x).iso.hom ≫
                ULift.up (((v i).app bS).toFunctor.map (e₂S.hom.app x))) := by
              rw [hup]
        _ = _ := by
              have hid : 𝟙 (((liftStrongTrans (v i)).app bS).toFunctor.obj
                    (eV.functor.obj ((c.app bS).toFunctor.obj x).snd)) ≫
                  ((liftStrongTrans (v i)).app bS).toFunctor.map (ULiftHom.up.map (e₂S.hom.app x)) =
                  ((liftStrongTrans (v i)).app bS).toFunctor.map (ULiftHom.up.map (e₂S.hom.app x)) :=
                Category.id_comp _
              rw [hid]
              rfl
    · ext
      · simp only [Functor.comp_map, Φ, CategoricalPullback.comp_fst,
          Stacks.CategoryTheory.Limits.CategoricalPullback.map_map_fst, CategoricalPullback.mkIso_hom_fst]
        change (e.hom.app bS).toFunctor.map (ULift.up ((c.app bS).toFunctor.map g).fst) ≫
            ((e.hom.app bS).toFunctor.map (ULift.up (e₁S.hom.app y)) ≫
            ecounit.hom.app (((a i).app bS).toFunctor.obj (ULiftHom.objUp.{u + 1, u + 1} y))) =
          ((e.hom.app bS).toFunctor.map (ULift.up (e₁S.hom.app x)) ≫
            ecounit.hom.app (((a i).app bS).toFunctor.obj (ULiftHom.objUp.{u + 1, u + 1} x))) ≫
            ((a i).app bS).toFunctor.map (ULift.up g)
        rw [← Category.assoc, ← (e.hom.app bS).toFunctor.map_comp]
        have h1 := congrArg (ULiftHom.up (C := E'.toSchPseudofunctor.obj bS)).map (e₁S.hom.naturality g)
        rw [Functor.map_comp, Functor.map_comp] at h1
        change (e.hom.app bS).toFunctor.map
            ((ULiftHom.up (C := E'.toSchPseudofunctor.obj bS)).map
                (((c ≫ TauCeti.Stack.twoFiberProduct.fst π' (v i)).app bS).toFunctor.map g) ≫
              (ULiftHom.up (C := E'.toSchPseudofunctor.obj bS)).map (e₁S.hom.app y)) ≫ _ = _
        rw [h1, (e.hom.app bS).toFunctor.map_comp, Category.assoc, Category.assoc]
        exact congrArg _ (ecounit.hom.naturality (((a i).app bS).toFunctor.map (ULift.up g)))
      · simp only [Functor.comp_map, Φ, K, Stacks.CategoryTheory.Limits.CategoricalPullback.map_map_snd,
          CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback,
          Functor.mapIso_hom, eV,
          CategoricalPullback.comp_snd, CategoricalPullback.mkIso_hom_snd]
        exact congrArg ULift.up (e₂S.hom.naturality g)
  have : (ULiftHom.up (C := (A i).toSchPseudofunctor.obj bS)).IsEquivalence :=
    ULiftHom.equiv.isEquivalence_functor
  have hCompEq : ((c.app bS).toFunctor ⋙ Φ).IsEquivalence :=
    Functor.isEquivalence_of_iso hnatIso.symm
  have hCeq : (c.app bS).toFunctor.IsEquivalence := by
    have h1 : (c.app bS).toFunctor ≅ ((c.app bS).toFunctor ⋙ Φ) ⋙ Φ.inv :=
      (Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft _ Φ.asEquivalence.unitIso ≪≫
        (Functor.associator _ _ _).symm
    exact Functor.isEquivalence_of_iso h1.symm
  exact inferInstance

end HodgeAtoms.Stack
