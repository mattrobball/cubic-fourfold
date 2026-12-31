module
public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes
import HodgeAtoms.Nodes.ROOT.cubic_nonrational_of_ambient
public import HodgeAtoms.Nodes.def.countable_union_complement.very_general_nonrational_interpretation

public section

namespace HodgeAtoms

/-- A very general smooth complex cubic fourfold is not rational. -/
@[blueprint "ROOT"]
theorem veryGeneralCubicFourfoldNonrational :
    «def.countable_union_complement.very_general_nonrational_interpretation».{0}.2.2 := by
  obtain ⟨U, hU, hAmbient⟩ := cubicAmbientSurfaceClasses
  exact ⟨U, hU, fun b hb => cubicNonrationalOfAmbient b (hAmbient b hb)⟩

end HodgeAtoms
