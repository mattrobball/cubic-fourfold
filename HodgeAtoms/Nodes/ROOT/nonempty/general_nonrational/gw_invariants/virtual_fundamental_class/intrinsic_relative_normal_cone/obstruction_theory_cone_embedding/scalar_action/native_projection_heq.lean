module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_operators.projections.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_mul_comparison

/-! Scalar multiplication and iteration after the projection to the total stack. -/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans


namespace HodgeAtoms

universe vc uc w

variable {C : Type uc} [Category.{vc} C] {R : Cᵒᵖ ⥤ CommRingCat.{w}}
    {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, w + 1}}
    {P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{w, w + 1}}

set_option hygiene false in
set_option quotPrecheck false in
local notation "NativeDomain" => 
  TauCeti.Stack.twoFiberProduct.{w + 1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P)

set_option hygiene false in
set_option quotPrecheck false in
local notation "SND" => Pseudofunctor.CoGrothendieck.map
  (TauCeti.Stack.twoFiberProduct.snd.{w + 1, w, vc, uc} (scalarProdSnd R X)
    (totalStackProj P))

set_option hygiene false in
set_option quotPrecheck false in
local notation "SNDSND" => Pseudofunctor.CoGrothendieck.map
  (TauCeti.Stack.twoFiberProduct.snd.{w + 1, w, vc, uc} (scalarProdSnd R X)
    (TauCeti.Stack.twoFiberProduct.snd.{w + 1, w, vc, uc} (scalarProdSnd R X)
      (totalStackProj P) ≫ totalStackProj P))

set_option hygiene false in
set_option quotPrecheck false in
local notation "MUL" => Pseudofunctor.CoGrothendieck.map
  (scalarMultiply (R := R) (P := P))

set_option hygiene false in
set_option quotPrecheck false in
local notation "triple(" d ", " r ")" => 
  (⟨(d).base, ⟨(Discrete.mk r, ((d).fiber.snd).base), (d).fiber, Iso.refl _⟩⟩ :
    (TauCeti.Stack.twoFiberProduct.{w + 1, w, vc, uc} (scalarProdSnd R X)
      (TauCeti.Stack.twoFiberProduct.snd.{w + 1, w, vc, uc} (scalarProdSnd R X)
        (totalStackProj P) ≫ totalStackProj P)).CoGrothendieck)

/-- On morphisms of points carrying a scalar, scalar multiplication keeps the inner morphism. -/
theorem multiply_triple_heq (d₁ d₂ : (NativeDomain).CoGrothendieck) (r₁ : R.obj (op d₁.base))
    (r₂ : R.obj (op d₂.base)) (t : triple(d₂, r₂) ⟶ triple(d₁, r₁)) (e : d₂ ⟶ d₁)
    (ht : (SNDSND).map t = e) : HEq ((SND).map ((MUL).map t)) ((SND).map e) :=
  heq_of_eq ((map_scalarMultiply_map_snd t).trans (congrArg (SND).map ht))

/-- On morphisms of points carrying a scalar, the iterated action is the action applied to the
inner morphism. -/
theorem iterate_triple_heq (action : NativeDomain ⟶ totalStack P)
    (d₁ d₂ : (NativeDomain).CoGrothendieck) (r₁ : R.obj (op d₁.base))
    (r₂ : R.obj (op d₂.base)) (t : triple(d₂, r₂) ⟶ triple(d₁, r₁)) (e : d₂ ⟶ d₁)
    (ht : (SNDSND).map t = e) :
    HEq ((SND).map ((Pseudofunctor.CoGrothendieck.map (scalarIterate action)).map t))
      ((Pseudofunctor.CoGrothendieck.map action).map e) :=
  heq_of_eq ((map_scalarIterate_map_snd action t).trans
    (congrArg (Pseudofunctor.CoGrothendieck.map action).map ht))

end HodgeAtoms
