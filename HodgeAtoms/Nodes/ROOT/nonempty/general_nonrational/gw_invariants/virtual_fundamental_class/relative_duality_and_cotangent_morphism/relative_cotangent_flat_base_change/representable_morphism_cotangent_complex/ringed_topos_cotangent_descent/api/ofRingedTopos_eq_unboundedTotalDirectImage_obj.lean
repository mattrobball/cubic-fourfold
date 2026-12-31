module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_descent
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_descent
public section

open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

universe u

/-- The descent object is the unbounded derived direct image of the cotangent complex. -/
@[blueprint "HodgeAtoms.Stack.relativeCotangentDescentObject.ofRingedTopos_eq_unboundedTotalDirectImage_obj"]
theorem relativeCotangentDescentObject.ofRingedTopos_eq_unboundedTotalDirectImage_obj
    {C D E : Type u} [SmallCategory C] [SmallCategory D] [SmallCategory E]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {L : GrothendieckTopology E}
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify K AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {A : Sheaf J CommRingCat.{u}} {B : Sheaf K CommRingCat.{u}} {R : Sheaf L CommRingCat.{u}}
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf B))]
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf R))]
    (f : Sheaf.RingedToposMorphism A B) (ε : Sheaf.RingedToposMorphism R B) :
    letI := _root_.Child1 ε
    relativeCotangentDescentObject.ofRingedTopos f ε =
      (unboundedTotalDirectImage ε).obj (ringedToposCotangentComplex f) := by
  letI := _root_.Child1 ε
  rfl

end HodgeAtoms.Stack
