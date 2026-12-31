module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.geometric_iso_from_inverse_image

public section

open CategoryTheory

namespace HodgeAtoms.Stack

universe w

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
  {f g : Sheaf.RingedToposMorphism R S}

/-- The underlying geometric 2-morphism of `ringedToposIsoSymm e` is induced from the inverse of
the inverse-image natural isomorphism of `e`. -/
@[simp]
theorem ringedToposIsoSymm_toGeometricIso (e : Sheaf.RingedToposMorphism.Iso f g) :
    (ringedToposIsoSymm e).toGeometricIso =
      Sheaf.RingedToposMorphism.geometricIsoFromInverseImage e.toGeometricIso.alpha.symm := by
  rfl

/-- The inverse-image natural isomorphism of `ringedToposIsoSymm e` is the inverse of the
inverse-image natural isomorphism of `e`. -/
@[simp]
theorem ringedToposIsoSymm_alpha (e : Sheaf.RingedToposMorphism.Iso f g) :
    (ringedToposIsoSymm e).toGeometricIso.alpha = e.toGeometricIso.alpha.symm := by
  rfl

end HodgeAtoms.Stack
