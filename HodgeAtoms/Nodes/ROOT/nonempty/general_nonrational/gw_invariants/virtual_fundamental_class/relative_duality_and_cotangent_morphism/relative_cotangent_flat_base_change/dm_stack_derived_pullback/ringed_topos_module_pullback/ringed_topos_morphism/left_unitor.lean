module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.invertible_two_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_unitor_compatibility

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
universe w

@[expose] section

namespace CategoryTheory.Sheaf.RingedToposMorphism

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable {B : Type w} [Category.{w} B] {H : GrothendieckTopology B}

/-- Canonical invertible 2-morphism from identity followed by f to f. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.left_unitor"]
noncomputable def leftUnitor {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (f : RingedToposMorphism R S) : Iso (comp (id R) f) f :=
  Iso.mk (geometricIsoFromInverseImage
        (f := GeometricMorphism.comp (GeometricMorphism.id J) f.geometric)
        (g := f.geometric) (Functor.leftUnitor f.geometric.L))
    (ringedUnitorCompatibility f).1

end CategoryTheory.Sheaf.RingedToposMorphism

end

end
