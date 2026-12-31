module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Discrete.SumsProducts
import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.AlgebraicGeometry.AffineSpace.Ring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.cone_represented_stack_scaling_fibre_public.scaleCoordinates

@[expose] public noncomputable section

open CategoryTheory Limits Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CartesianMonoidalCategory MonoidalCategory HodgeAtoms.Stack CategoricalPullback
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Cones

universe u

set_option quotPrecheck false

namespace RepresentedCone

attribute [local instance] CategoryTheory.uliftCategory

local notation "fibre(" W ", " T ")" => (schemeStack W).toSchPseudofunctor.obj ⟨op T⟩


variable {S U : Scheme.{u}} (sU : U ⟶ S) (C : Over U)
set_option hygiene false in
local notation "L" => (AffineSpace PUnit.{u + 1} U).asOver U
set_option hygiene false in
local notation "D" => actionDomain (schemeStack U) (schemeStack C.left)
  (HodgeAtoms.schemeStackMap C.hom) (HodgeAtoms.schemeStackMap sU)





set_option hygiene false in
local notation "lineMap" => HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)
set_option hygiene false in
local notation "baseMap" => HodgeAtoms.schemeStackMap sU
set_option hygiene false in
local notation "coneMap" => HodgeAtoms.schemeStackMap C.hom
set_option hygiene false in
local notation "lineBase" => TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} lineMap baseMap
set_option hygiene false in
local notation "scalarProjection" =>
  TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} lineBase coneMap ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} lineMap baseMap
set_option hygiene false in
local notation "coneProjection" => TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} lineBase coneMap

/-- Project to the scalar and the cone point before applying the scaling functor. -/
def scaleApp (γ : L ⊗ C ⟶ C) (T : Scheme.{u}) : (D).obj ⟨op T⟩ ⥤ fibre(C.left, T) :=
  (((scalarProjection).app ⟨op T⟩).toFunctor.prod' ((coneProjection).app ⟨op T⟩).toFunctor) ⋙
    scaleCoordinates S U sU C γ T


end RepresentedCone

end HodgeAtoms.Cones
