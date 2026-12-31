module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.action_domain
public import Mathlib.CategoryTheory.Discrete.SumsProducts
import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.AlgebraicGeometry.AffineSpace.Ring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.cone_represented_stack_scaling_fibre_public.scalePoint

@[expose] public noncomputable section

open CategoryTheory Limits Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CartesianMonoidalCategory MonoidalCategory HodgeAtoms.Stack CategoricalPullback
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Cones

universe u

set_option quotPrecheck false

namespace RepresentedCone

attribute [local instance] CategoryTheory.uliftCategory



variable {S U : Scheme.{u}} (sU : U ⟶ S) (C : Over U)
set_option hygiene false in
local notation "L" => (AffineSpace PUnit.{u + 1} U).asOver U
set_option hygiene false in
local notation "D" => actionDomain (schemeStack U) (schemeStack C.left)
  (HodgeAtoms.schemeStackMap C.hom) (HodgeAtoms.schemeStackMap sU)



set_option hygiene false in
local notation "Points(" W ", " T ")" => ULift.{u + 1} (Discrete (T ⟶ W))

/-- For `U ⟶ S`, a cone `C` over `U` with scaling `γ`, and a test scheme `T`,
the functor on discrete categories of `T`-points induced by scaling with the
affine-line coordinate over `S`. -/
def scaleCoordinates (S U : Scheme.{u}) (_sU : U ⟶ S) (C : Over U)
    (γ : L ⊗ C ⟶ C) (T : Scheme.{u}) :
    Points(AffineSpace PUnit.{u + 1} S, T) × Points(C.left, T) ⥤ Points(C.left, T) :=
  (ULift.downFunctor.prod ULift.downFunctor) ⋙ Discrete.productEquiv.inverse ⋙
    Discrete.functor (fun x : (T ⟶ AffineSpace PUnit.{u + 1} S) × (T ⟶ C.left) =>
      Discrete.mk (scalePoint C γ T (x.1.appTop (AffineSpace.coord S PUnit.unit)) x.2)) ⋙
    ULift.upFunctor




end RepresentedCone

end HodgeAtoms.Cones
