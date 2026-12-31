module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.geometric_iso_from_inverse_image.unit_compatibility
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.geometric_iso_from_inverse_image.counit_compatibility
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism.geometric_morphism_data_public.Iso
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
universe w

@[expose] section

namespace CategoryTheory.Sheaf.RingedToposMorphism

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- Extend the specified inverse-image isomorphism to the adjunction-compatible
geometric 2-morphism by Mathlib's adjoint conjugation. The resulting projections
reduce by `rfl` to `alpha = a` and `beta = conjugateIsoEquiv f.adj g.adj a.symm`;
the unit and counit compatibility proofs are supplied by the existing lemmas. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.geometric_iso_from_inverse_image"]
def geometricIsoFromInverseImage {f g : GeometricMorphism J K} (a : f.L ≅ g.L) :
    GeometricMorphism.Iso f g where
  alpha := a
  beta := conjugateIsoEquiv f.adj g.adj a.symm
  unit_compat := geometricIsoFromInverseImage_unit_compatibility a
  counit_compat := geometricIsoFromInverseImage_counit_compatibility a

end CategoryTheory.Sheaf.RingedToposMorphism

end

end
