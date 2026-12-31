module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.invertible_two_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.geometric_iso_from_inverse_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comparison_helpers

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
universe w

@[expose] section

namespace CategoryTheory.Sheaf.RingedToposMorphism

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- Vertical composition of invertible 2-morphisms. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_vertical_composition"]
noncomputable def Iso.trans {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {f g h : RingedToposMorphism R S} (t : Iso f g) (u : Iso g h) : Iso f h :=
  Iso.mk (geometricIsoFromInverseImage (f := f.geometric) (g := h.geometric)
    (t.toGeometricIso.alpha ≪≫ u.toGeometricIso.alpha)) (by
    rw [twoMorphismComparisonFunctoriality.2 f.geometric g.geometric h.geometric t.toGeometricIso u.toGeometricIso]
    change ((inverseImageTwoMorphismComparison t.toGeometricIso).hom.app R ≫
      (inverseImageTwoMorphismComparison u.toGeometricIso).hom.app R) ≫ h.structureMap = f.structureMap
    rw [Category.assoc, u.structureMap_compat, t.structureMap_compat])

end CategoryTheory.Sheaf.RingedToposMorphism

end

end
