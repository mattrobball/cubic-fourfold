module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDerivedMonoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDerivedMonoidal.api

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- In any universe, the oplax monoidal structure on derived pullback has invertible
comparison maps. -/
@[blueprint "scheme_derived_pullback_strong_all_universes"]
theorem schemeDerivedPullbackStrongAllUniverses {X Y : Scheme.{u}} (f : X ⟶ Y) :
    schemeDerivedPullbackIsStrong f :=
  schemeDerivedPullback_isStrong f

end HodgeAtoms
