module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_square
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows

import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_square.api

public section
open CategoryTheory Opposite AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map)
namespace HodgeAtoms.Stack
universe u

set_option backward.isDefEq.respectTransparency false in
/-- The tests of a scheme over a base form a cone to that scheme
in the slice category, with the test maps as underlying arrows. -/
theorem schemeStackTestCone {S : Scheme.{u}} (U : Over S) :
    let D := (schemeStack U.left).toSchPseudofunctor
    let s : D ⟶ (schemeStack S).toSchPseudofunctor := schemeStackMap U.hom
    let K := map s ⋙ schemeStackTotalFunctor S
    ∃ g : ∀ x, K.obj x ⟶ U, (∀ x, ∃ h, (g x).left = eqToHom h ≫ x.fiber.down.as) ∧
      ∀ {x z} (k : x ⟶ z), K.map k ≫ g z = g x := by
  intro D s K
  let q (x : D.CoGrothendieck) : (K.obj x).left = x.base :=
    Functor.congr_obj (schemeStackTotalFunctor_forget (S := S)) ((map s).obj x)
  have test (x : D.CoGrothendieck) : ∃ g : K.obj x ⟶ U,
      g.left = eqToHom (q x) ≫ x.fiber.down.as := by
    let i := schemeStackTotalFunctor_obj S ((map s).obj x)
    refine ⟨eqToHom i ≫ Over.homMk (V := U) x.fiber.down.as rfl, ?_⟩
    exact congrArg (· ≫ x.fiber.down.as) (eqToHom_map (Over.forget S) i)
  choose g hg using test
  refine ⟨g, fun x => ⟨q x, hg x⟩, ?_⟩
  intro x z k
  ext1
  have hk' : (K.map k).left ≫ eqToHom (q z) = eqToHom (q x) ≫ k.base :=
    by
      have hn := (eqToHom (schemeStackTotalFunctor_forget (S := S))).naturality ((map s).map k)
      rw [eqToHom_app, eqToHom_app] at hn
      exact hn
  change (K.map k).left ≫ (g z).left = (g x).left
  rw [hg, hg, ← Category.assoc, hk', Category.assoc, schemeStack_arrow_base k]

end HodgeAtoms.Stack
