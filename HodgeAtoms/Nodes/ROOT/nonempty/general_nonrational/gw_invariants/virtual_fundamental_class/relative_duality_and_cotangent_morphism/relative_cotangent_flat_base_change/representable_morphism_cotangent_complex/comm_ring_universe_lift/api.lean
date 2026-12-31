module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.comm_ring_universe_lift
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.comm_ring_universe_lift
public section
open CategoryTheory
namespace HodgeAtoms
universe u v
/-- The universe lift sends a lifted element through the original ring map. -/
theorem commRingUniverseLift_map_up {R S : CommRingCat.{u}} (f : R ⟶ S) (x : R) :
    (commRingUniverseLift.{v, u}.map f).hom (ULift.up x) = ULift.up (f.hom x) := by
  rfl
end HodgeAtoms
