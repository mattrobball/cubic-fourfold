module


public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
public import HodgeAtoms.Nodes.«def».stack_layer.pseudofunctor_shrink_homs
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal





set_option genInjectivity false in
set_option genSizeOf false in
/-- The slice-stack and pointed contracting affine-line action data on a quotient
pseudofunctor over a scheme `T`. -/
structure RelativeConePointedActionData {T : Scheme.{u}}
    (F : LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{u + 1, u + 1}) where
  locallySmall : ∀ U, LocallySmall.{u} (F.obj U)
  groupoid : letI : ∀ U, LocallySmall.{u} (F.obj U) := locallySmall
    ∀ U : (Over T)ᵒᵖ, IsGroupoid ((Pseudofunctor.shrinkHoms F).obj ⟨U⟩)
  stack : letI : ∀ U, LocallySmall.{u} (F.obj U) := locallySmall
    (Pseudofunctor.shrinkHoms F).IsStack (Scheme.fppfTopology.over T)
  action : letI : ∀ U, LocallySmall.{u} (F.obj U) := locallySmall
    Cones.PointedContractingA1Action (schemeStack T)
      (StackOver.ofSlice (Pseudofunctor.shrinkHoms F) groupoid stack).X
      (StackOver.ofSlice (Pseudofunctor.shrinkHoms F) groupoid stack).toBase
      (HodgeAtoms.schemeStackMap (𝟙 T))













end HodgeAtoms.Stack
