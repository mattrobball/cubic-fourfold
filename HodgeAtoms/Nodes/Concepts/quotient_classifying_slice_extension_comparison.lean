module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_is_stack

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- On the bundled stack the actual classifying map realizes its slice
classifying transformation through the two marked total comparisons. -/
@[blueprint "quotient_classifying_slice_extension_comparison"]
theorem quotientClassifyingSliceExtensionComparison {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val) :
    let P := stackActionQuotientSlicePresentation G X A
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    let q := stackActionQuotientForget G X A
    let α := stackActionQuotientSliceForget G X A
    let c := sliceExtensionTotalComparison P.1
    ∃ j : Pseudofunctor.CoGrothendieck.map q.left ⋙ sliceExtensionTotalComparison H ≅
        c ⋙ Pseudofunctor.CoGrothendieck.map α, ∀ x,
      (Pseudofunctor.CoGrothendieck.forget H).IsHomLift (𝟙 (c.obj x).base) (j.hom.app x) := by
  intro P H q α c
  let hP := stackActionQuotient_isStack G X A P.1 P.2.val P.2.property
  let groupoid (U : (Over S)ᵒᵖ) : IsGroupoid (H.obj ⟨U⟩) :=
    inferInstanceAs (IsGroupoid (QuotientStackObj G.X (Over.mk (𝟙 S)) U.unop))
  dsimp only [q, stackActionQuotientForget]
  exact StackOver.ofSliceMap_comparison (F := P.1) (H := H)
    hP.1 groupoid hP.2 (quotientSlice_isStack G.X (Over.mk (𝟙 S))) α

end HodgeAtoms.Stack
