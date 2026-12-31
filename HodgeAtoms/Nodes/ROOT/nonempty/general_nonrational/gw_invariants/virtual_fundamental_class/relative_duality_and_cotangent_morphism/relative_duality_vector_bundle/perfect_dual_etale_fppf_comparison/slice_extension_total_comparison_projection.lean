module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison

@[expose] public noncomputable section

open CategoryTheory Opposite
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open CategoryTheory.Functor

set_option linter.style.haveILetI false
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory

namespace HodgeAtoms.Stack

universe v u w w'

variable {C : Type u} [Category.{v} C] {S : C}

set_option backward.isDefEq.respectTransparency false in
/-- The total comparison for the slice extension commutes with projection to the base. -/
@[blueprint "slice_extension_total_comparison_projection"]
def sliceExtensionTotalComparisonProjection
    (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}) :
    sliceExtensionTotalComparison F ⋙ totalProj F ≅ CoGrothendieck.forget (sliceExtension F) :=
  NatIso.ofComponents (fun A => eqToIso A.fiber.2) (by
    intro A B f
    haveI hfiber : IsHomLift (totalProj F) (𝟙 A.base) f.fiber.1 := f.fiber.2
    have : IsHomLift (totalProj F) f.base ((sliceExtensionTotalComparison F).map f) :=
      IsHomLift.comp_lift_id_left (totalProj F) f.base _ f.fiber.1
    exact (IsHomLift.commSq (totalProj F) f.base ((sliceExtensionTotalComparison F).map f)).w)

end HodgeAtoms.Stack
