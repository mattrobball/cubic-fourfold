module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_complex_public.cotangentCochainComplexOfSheafMap

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe u

/-- Descend the polynomial-resolution cotangent complex along a ringed augmentation. -/
@[blueprint "ringed_topos_cotangent_descent"]
def relativeCotangentDescentObject.ofRingedTopos
    {C D E : Type u} [SmallCategory C] [SmallCategory D] [SmallCategory E]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {L : GrothendieckTopology E}
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify K AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {A : Sheaf J CommRingCat.{u}} {B : Sheaf K CommRingCat.{u}} {R : Sheaf L CommRingCat.{u}}
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf B))]
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf R))]
    (f : Sheaf.RingedToposMorphism A B) (ε : Sheaf.RingedToposMorphism R B) :
    DerivedCategory (SheafOfModules.{u} (ringCatSheaf R)) := by
  letI := _root_.Child1 ε
  exact (unboundedTotalDirectImage ε).obj (ringedToposCotangentComplex f)

end HodgeAtoms.Stack
