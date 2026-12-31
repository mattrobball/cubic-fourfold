module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.cone_represented_stack_scaling_fibre
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.cone_represented_stack_scaling_fibre_public.scaleApp
public import Mathlib.CategoryTheory.Monoidal.Subcategory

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

set_option maxHeartbeats 400000 in
/-- Cone scaling commutes with restriction, in the scheme-valued output fibre. -/
@[blueprint "cone_represented_stack_scaling_restrict"]
theorem scaleApp_restrict (γ : L ⊗ C ⟶ C) {T T' : Scheme.{u}} (f : T' ⟶ T)
    (x : (D).obj ⟨op T⟩) :
    ((((D).map f.op.toLoc).toFunctor ⋙ scaleApp sU C γ T').obj x).down.as =
      ((scaleApp sU C γ T ⋙
        ((schemeStack C.left).toSchPseudofunctor.map f.op.toLoc).toFunctor).obj x).down.as := by
  exact scalePoint_compCoordinates (S := S) C γ f x.fst.fst.down.as x.snd.down.as

end RepresentedCone

end HodgeAtoms.Cones
