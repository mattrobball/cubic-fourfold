module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_operators
import all HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_operators
import all HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_domain_lift
import all HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_domain_lift_components

/-! The scalar multiplication and iteration operators after the projection to the total stack. -/

public section

open CategoryTheory Bicategory Opposite Limits
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map)

universe vc uc w

namespace HodgeAtoms.Stack

/-- Morphisms under a composite of maps. -/
theorem coGrothendieckMap_comp_map {C : Type uc} [Category.{vc} C]
    {F G H : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, w + 1}} (α : F ⟶ G) (β : G ⟶ H)
    {a b : F.CoGrothendieck} (t : a ⟶ b) :
    (map (α ≫ β)).map t = (map β).map ((map α).map t) := by
  have h := Functor.congr_hom (Pseudofunctor.CoGrothendieck.map_comp_eq α β) t
  refine h.trans ?_
  exact (Category.id_comp _).trans (Category.comp_id _)

variable {C : Type uc} [Category.{vc} C]
  {R : Cᵒᵖ ⥤ CommRingCat.{w}}
  {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, w + 1}}
  {P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{w, w + 1}}

set_option quotPrecheck false

set_option hygiene false in
local notation "D" => TauCeti.Stack.twoFiberProduct.{w+1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P)
set_option hygiene false in
local notation "prE" => TauCeti.Stack.twoFiberProduct.snd.{w+1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P)
set_option hygiene false in
local notation "D₂" => TauCeti.Stack.twoFiberProduct.{w+1, w, vc, uc} (scalarProdSnd R X) (prE ≫ totalStackProj P)
set_option hygiene false in
local notation "prD" => TauCeti.Stack.twoFiberProduct.snd.{w+1, w, vc, uc} (scalarProdSnd R X) (prE ≫ totalStackProj P)

set_option backward.isDefEq.respectTransparency false in
/-- A lift to the scalar action domain followed by the projection is the original map. -/
theorem map_scalarDomainLift_map_snd
    {K : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, w + 1}} (q : K ⟶ totalStack P)
    (r : ∀ T, K.obj T → R.obj T.as)
    (rMap : ∀ T {x y : K.obj T}, (x ⟶ y) → r T x = r T y)
    (rPull : ∀ {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (x : K.obj a),
      R.map f.as (r a x) = r b ((K.map f).toFunctor.obj x))
    {a b : K.CoGrothendieck} (t : a ⟶ b) :
    (map prE).map ((map (scalarDomainLift q r rMap rPull)).map t) = (map q).map t := by
  apply Pseudofunctor.CoGrothendieck.Hom.ext
  case hfg₁ => rfl
  case hfg₂ =>
    refine Eq.trans ?_ (Category.comp_id _).symm
    exact Category.comp_id _

/-- After projecting to the total stack, scalar multiplication keeps the inner point. -/
theorem map_scalarMultiply_map_snd {a b : (D₂).CoGrothendieck} (t : a ⟶ b) :
    (map prE).map ((map (scalarMultiply (R := R) (P := P))).map t) =
      (map prE).map ((map prD).map t) := by
  unfold scalarMultiply
  refine Eq.trans ?_ (coGrothendieckMap_comp_map prD prE t)
  refine map_scalarDomainLift_map_snd _ _ _ ?_ t
  exact fun f x => map_mul (R.map f.as).hom x.fst.1.as x.snd.fst.1.as

/-- After projecting to the total stack, scalar iteration is the action on the inner point. -/
theorem map_scalarIterate_map_snd (action : D ⟶ totalStack P) {a b : (D₂).CoGrothendieck}
    (t : a ⟶ b) :
    (map prE).map ((map (scalarIterate action)).map t) =
      (map action).map ((map prD).map t) := by
  unfold scalarIterate
  refine Eq.trans ?_ (coGrothendieckMap_comp_map prD action t)
  exact map_scalarDomainLift_map_snd _ _ _ (fun _ _ => rfl) t

end HodgeAtoms.Stack
