module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image

public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace CategoryTheory.Sheaf

universe w

/-- Evaluating the internal scalar action on a pair of sections gives the
scalar action of the corresponding section module. -/
theorem moduleSheafScalarAction_hom_app_pair
    {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
    (R : Sheaf J CommRingCat.{w}) (M : SheafOfModules.{w} (ringCatSheaf R))
    (U : Cᵒᵖ) (r : (ringCatSheaf R).obj.obj U) (x : M.val.obj U) :
    (moduleSheafScalarAction R M).hom.app U (r, x) = r • x := by
  rfl

end CategoryTheory.Sheaf
