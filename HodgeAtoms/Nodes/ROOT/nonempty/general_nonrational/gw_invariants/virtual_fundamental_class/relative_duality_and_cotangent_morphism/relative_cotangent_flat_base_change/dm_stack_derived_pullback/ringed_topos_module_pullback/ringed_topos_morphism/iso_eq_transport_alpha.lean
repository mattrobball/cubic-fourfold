module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_identity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism

public section

open CategoryTheory

universe w

namespace CategoryTheory.Sheaf.RingedToposMorphism.Iso

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
  {f g : RingedToposMorphism R S}

/-- The inverse-image part of the invertible 2-morphism induced by an equality
of ringed-topos morphisms is the identification of inverse-image functors
induced by the equality. -/
theorem eq_transport_alpha (h : f = g) :
    ((h ▸ Iso.refl f : Iso f g).toGeometricIso.alpha) =
      eqToIso (congrArg (fun k => k.geometric.L) h) := by
  cases h
  rfl

end CategoryTheory.Sheaf.RingedToposMorphism.Iso
