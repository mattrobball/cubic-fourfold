module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_ring_map
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_ring_map

public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- The ring map moduleDirectImageRingMap φ is the forgetting of commutativity on the
transpose of φ.structureMap along the ringed inverse/direct adjunction. -/
@[blueprint "CategoryTheory.Sheaf.moduleDirectImageRingMap_def"]
theorem moduleDirectImageRingMap_def
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : RingedToposMorphism R S) :
    moduleDirectImageRingMap φ =
      (sheafCompose J (forget₂ CommRingCat RingCat.{w})).map
        (((RingedToposMorphism.ringedInverseDirectAdjunction φ.geometric).homEquiv R S)
          φ.structureMap) := by
  rfl

end CategoryTheory.Sheaf
