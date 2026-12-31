module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback_public.pullbackStackOver

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open scoped Bicategory

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "OverMap" r:arg => (Over.map r).op.toPseudofunctor

variable {T W : Scheme.{0}} (r : W ⟶ T)
    {F : LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    (A : RelativeConePointedActionData F)

/-- Coherence of the specified pullback of the vertex, scalar action and its
comparison isomorphisms along the slice projection. -/
def RelativeConePointedActionData.PullbackCoherent : Prop :=
  Cones.coherentComparisons (schemeStack W) (pullbackStackOver r A.locallySmall A.groupoid A.stack).X
    (pullbackStackOver r A.locallySmall A.groupoid A.stack).toBase (schemeStackMap (𝟙 W))
    (pullbackZeroSection r A) (pullbackZeroSectionOver r A)
    (pullbackActionMap r A) (pullbackActionOver r A)
    (pullbackUnitIso r A) (pullbackZeroIso r A) (pullbackAssocIso r A)
    (fun f s => pullbackRestrictSection r A f s)

/-- The specified pullback action on the slice stack, with the prescribed
coherence equations. -/
def pullbackPointedAction (h : A.PullbackCoherent r) :
    Cones.PointedContractingA1Action (schemeStack W) (pullbackStackOver r A.locallySmall A.groupoid A.stack).X
      (pullbackStackOver r A.locallySmall A.groupoid A.stack).toBase (schemeStackMap (𝟙 W)) where
  zeroSection := pullbackZeroSection r A
  zeroSection_over := pullbackZeroSectionOver r A
  action := pullbackActionMap r A
  action_over := pullbackActionOver r A
  unitIso := pullbackUnitIso r A
  zeroIso := pullbackZeroIso r A
  assocIso := pullbackAssocIso r A
  restrictSection f s := pullbackRestrictSection r A f s
  coherence := h

/-- Pull back the fixed action, using the comparisons lifted through the
faithful slice projection. -/
def RelativeConePointedActionData.pullback (h : A.PullbackCoherent r) :
    RelativeConePointedActionData ((OverMap r).comp F) where
  locallySmall := overMapLocallySmall r F A.locallySmall
  groupoid U := A.groupoid (op ((Over.map r).obj U.unop))
  stack := @sliceOverMap_shrinkHoms_isStack T W r F A.locallySmall A.stack
  action := pullbackPointedAction r A h

end HodgeAtoms.Stack
