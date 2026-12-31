module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.invertible_two_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_associator_compatibility

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
universe w

@[expose] section

namespace CategoryTheory.Sheaf.RingedToposMorphism

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable {B : Type w} [Category.{w} B] {H : GrothendieckTopology B}
variable {E : Type w} [Category.{w} E] {I : GrothendieckTopology E}

/-- Canonical associator, with the functor associator as its inverse-image part
and Mathlib's conjugate adjoint isomorphism as its direct-image part. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.associator"]
noncomputable def associator
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {T : Sheaf H CommRingCat.{w}} {U : Sheaf I CommRingCat.{w}}
    (f : RingedToposMorphism R S) (g : RingedToposMorphism S T)
    (h : RingedToposMorphism T U) : Iso (comp (comp f g) h) (comp f (comp g h)) :=
  Iso.mk (geometricIsoFromInverseImage
    (f := GeometricMorphism.comp (GeometricMorphism.comp f.geometric g.geometric) h.geometric)
    (g := GeometricMorphism.comp f.geometric (GeometricMorphism.comp g.geometric h.geometric))
    (Functor.associator f.geometric.L g.geometric.L h.geometric.L))
    (ringedAssociatorCompatibility f g h)

end CategoryTheory.Sheaf.RingedToposMorphism

end

end
