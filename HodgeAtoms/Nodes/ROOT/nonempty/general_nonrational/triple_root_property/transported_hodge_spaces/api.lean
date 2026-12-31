module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property.transported_hodge_spaces
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property.transported_hodge_spaces
import HodgeAtoms.Blueprint.Attr

public section

open AlgebraicGeometry

namespace HodgeAtoms

/-- The two intrinsic scalar-first Hodge subspaces are the Betti transports of the
complex span of the rational Hodge classes and of the Hodge weight-two subspace. -/
theorem transportedHodgeSpaces_eq (Y : SmoothProjectiveComplexVariety) :
    transportedHodgeSpaces Y =
      ((hodgeClassSpaces Y).1.1.map (complexPointULiftToBetti Y.over).toLinearMap,
       (hodgeClassSpaces Y).1.2.map (complexPointULiftToBetti Y.over).toLinearMap) := rfl

end HodgeAtoms
