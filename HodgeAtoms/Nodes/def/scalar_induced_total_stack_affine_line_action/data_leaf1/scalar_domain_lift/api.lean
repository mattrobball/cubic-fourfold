module


public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_domain_lift
import all HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_domain_lift
import all HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_domain_lift_components
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_projection
import all HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_projection
import all HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.stack_two_fibre_products
import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProduct_universal
import all HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import all HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProduct_universal

public section

open CategoryTheory Bicategory Opposite Limits
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map)

universe vc uc w

namespace HodgeAtoms.Stack

variable {C : Type uc} [Category.{vc} C]
  {R : Cᵒᵖ ⥤ CommRingCat.{w}}
  {X : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, w + 1}}
  {P : LocallyDiscrete X.CoGrothendieckᵒᵖ ⥤ᵖ Cat.{w, w + 1}}
  {K : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, w + 1}}

set_option quotPrecheck false

local notation "D" => TauCeti.Stack.twoFiberProduct.{w + 1, w, vc, uc}
  (scalarProdSnd R X) (totalStackProj P)

variable (q : K ⟶ totalStack P)
  (r : ∀ T, K.obj T → R.obj T.as)
  (rMap : ∀ T {x y : K.obj T}, (x ⟶ y) → r T x = r T y)
  (rPull : ∀ {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (x : K.obj a),
    R.map f.as (r a x) = r b ((K.map f).toFunctor.obj x))

/-- The total functor of a scalar-domain lift preserves the projection through the second factor. -/
@[blueprint "scalar_domain_lift_total_projection"]
theorem scalarDomainLift_totalProjection :
    map (scalarDomainLift q r rMap rPull) ⋙
      map (TauCeti.Stack.twoFiberProduct.snd.{w + 1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P)) ⋙
      map (totalStackProj P) =
      map q ⋙ map (totalStackProj P) := by
  have strongTrans_ext_local : ∀ {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, w + 1}}
      {α β : F ⟶ G}, (∀ T, α.app T = β.app T) →
      (∀ {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (x : F.obj a),
        HEq ((α.naturality f).hom.toNatTrans.app x) ((β.naturality f).hom.toNatTrans.app x)) →
      α = β := by
    intro F G α β happ hnat
    cases α with | mk app₁ nat₁ nn₁ ni₁ nc₁ =>
    cases β with | mk app₂ nat₂ nn₂ ni₂ nc₂ =>
    have happ' : app₁ = app₂ := funext happ
    subst happ'
    congr 1
    funext a b f
    apply Iso.ext
    apply Cat.Hom₂.ext
    ext x
    exact eq_of_heq (hnat f x)
  have hcomp : scalarDomainLift q r rMap rPull ≫
      TauCeti.Stack.twoFiberProduct.snd (scalarProdSnd R X) (totalStackProj P) = q := by
    have happ : ∀ T, (scalarDomainLift q r rMap rPull ≫
        TauCeti.Stack.twoFiberProduct.snd (scalarProdSnd R X) (totalStackProj P)).app T =
        q.app T := by
      intro T
      apply Cat.Hom.ext
      rfl
    apply strongTrans_ext_local happ
    intro a b f x
    have hb : (scalarDomainLift q r rMap rPull ≫
        TauCeti.Stack.twoFiberProduct.snd (scalarProdSnd R X) (totalStackProj P)).app b =
        q.app b := happ b
    have ha : (scalarDomainLift q r rMap rPull ≫
        TauCeti.Stack.twoFiberProduct.snd (scalarProdSnd R X) (totalStackProj P)).app a =
        q.app a := happ a
    let hq : (K.map f ≫ (scalarDomainLift q r rMap rPull ≫
        TauCeti.Stack.twoFiberProduct.snd (scalarProdSnd R X) (totalStackProj P)).app b ≅
        (scalarDomainLift q r rMap rPull ≫
          TauCeti.Stack.twoFiberProduct.snd (scalarProdSnd R X) (totalStackProj P)).app a ≫
          (totalStack P).map f) :=
      hb.symm ▸ ha.symm ▸ q.naturality f
    have hqh : HEq (hq.hom.toNatTrans.app x) ((q.naturality f).hom.toNatTrans.app x) := by
      dsimp [hq]
      cases hb
      cases ha
      rfl
    refine HEq.trans (b := hq.hom.toNatTrans.app x) ?_ hqh
    apply heq_of_eq
    have h := Pseudofunctor.StrongTrans.comp_naturality_hom_app
      (scalarDomainLift q r rMap rPull)
      (TauCeti.Stack.twoFiberProduct.snd (scalarProdSnd R X) (totalStackProj P)) f x
    simp only [Pseudofunctor.StrongTrans.comp_app] at h
    rw [h]
    cases hb
    cases ha
    dsimp [hq]
    change (((scalarDomainLift q r rMap rPull).naturality f).hom.toNatTrans.app x).snd ≫
      𝟙 _ = _
    simp [scalarDomainLift, scalarDomainLiftNat, scalarDomainLiftNatApp,
      CategoricalPullback.mkIso]
    exact Category.comp_id _
  calc
    map (scalarDomainLift q r rMap rPull) ⋙
        map (TauCeti.Stack.twoFiberProduct.snd.{w + 1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P)) ⋙
        map (totalStackProj P) = (map (scalarDomainLift q r rMap rPull) ⋙
        map (TauCeti.Stack.twoFiberProduct.snd.{w + 1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P))) ⋙
        map (totalStackProj P) := (Functor.assoc _ _ _).symm
    _ = map (scalarDomainLift q r rMap rPull ≫
          TauCeti.Stack.twoFiberProduct.snd (scalarProdSnd R X) (totalStackProj P)) ⋙
        map (totalStackProj P) := by
      rw [Pseudofunctor.CoGrothendieck.map_comp_eq]
    _ = map ((scalarDomainLift q r rMap rPull ≫
          TauCeti.Stack.twoFiberProduct.snd (scalarProdSnd R X) (totalStackProj P)) ≫
          totalStackProj P) :=
      (Pseudofunctor.CoGrothendieck.map_comp_eq _ _).symm
    _ = map (q ≫ totalStackProj P) := by rw [hcomp]
    _ = map q ⋙ map (totalStackProj P) :=
      Pseudofunctor.CoGrothendieck.map_comp_eq q (totalStackProj P)

end HodgeAtoms.Stack
