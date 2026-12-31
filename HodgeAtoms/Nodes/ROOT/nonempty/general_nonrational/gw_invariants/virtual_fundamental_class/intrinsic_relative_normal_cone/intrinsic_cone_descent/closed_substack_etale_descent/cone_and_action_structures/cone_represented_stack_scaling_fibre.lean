module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Discrete.SumsProducts
import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.AlgebraicGeometry.AffineSpace.Ring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.cone_represented_stack_scaling_fibre_public.scalePoint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.cone_represented_stack_scaling_fibre_public.scalePoint.api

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







theorem scalePoint_compCoordinates (γ : L ⊗ C ⟶ C) {T T' : Scheme.{u}} (f : T' ⟶ T)
    (a : T ⟶ AffineSpace PUnit.{u + 1} S) (c : T ⟶ C.left) :
    scalePoint C γ T' ((f ≫ a).appTop (AffineSpace.coord S PUnit.unit)) (f ≫ c) =
      f ≫ scalePoint C γ T (a.appTop (AffineSpace.coord S PUnit.unit)) c := by
  rw [Scheme.Hom.comp_appTop]
  exact scalePoint_comp C γ f _ _

end RepresentedCone

end HodgeAtoms.Cones
