module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.structure_sheaf_section_of_ringed_retraction
import all HodgeAtoms.Nodes.Concepts.structure_sheaf_section_of_ringed_retraction

public section

open CategoryTheory CategoryTheory.Sheaf

namespace HodgeAtoms.Stack

universe w

/-- The underlying morphism of the section induced by a ringed retraction:
transport along the identity and composition comparisons, then the inverse
image of the structure map of the retraction. -/
theorem structureSheafSectionOfRingedRetraction_fst
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {B : Sheaf J CommRingCat.{w}} {R : Sheaf K CommRingCat.{w}}
    (p : RingedToposMorphism B R) (d : RingedToposMorphism R B)
    (e : RingedToposMorphism.Iso (p.comp d) (RingedToposMorphism.id B)) :
    (structureSheafSectionOfRingedRetraction p d e).1 =
      (RingedToposMorphism.inverseImageIdentityComparison J).inv.app B ≫
        (RingedToposMorphism.inverseImageTwoMorphismComparison e.toGeometricIso).inv.app B ≫
          (RingedToposMorphism.inverseImageCompositionComparison p.geometric d.geometric).hom.app B ≫
            (ringedInverseImage d.geometric).map p.structureMap := by
  rfl

end HodgeAtoms.Stack
