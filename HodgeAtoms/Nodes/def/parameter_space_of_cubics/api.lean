module

public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics
import all HodgeAtoms.Nodes.«def».parameter_space_of_cubics

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

/-- The ambient parameter object in the smooth-cubic data is the projective space of cubic forms. -/
theorem cubicParameterSpace_fst :
    «def.parameter_space_of_cubics».1 =
      «def.parameter_space_of_cubics.projective_space_of_forms» := rfl

/-- The restricted universal cubic is the pullback of the universal hypersurface
along the inclusion of the smooth locus. -/
theorem cubicParameterFamily_isPullback :
    let C := «def.parameter_space_of_cubics»
    let U := «def.parameter_space_of_cubics.universal_hypersurface»
    IsPullback (pullback.fst U.hom C.2.1.ι) C.2.2.2 U.hom C.2.1.ι :=
  IsPullback.of_hasPullback _ _

end HodgeAtoms
