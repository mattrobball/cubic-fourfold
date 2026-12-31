module

import all HodgeAtoms.Nodes.«def».parameter_space_of_cubics.universal_hypersurface
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.universal_hypersurface_public.universalCubicChartEquation
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.universal_hypersurface_public.universalCubicChartImmersion
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.universal_hypersurface_public.universal_hypersurface
import all HodgeAtoms.Nodes.«def».parameter_space_of_cubics.universal_hypersurface_public.universalCubicChartEquation
import all HodgeAtoms.Nodes.«def».parameter_space_of_cubics.universal_hypersurface_public.universalCubicChartImmersion
import all HodgeAtoms.Nodes.«def».parameter_space_of_cubics.universal_hypersurface_public.universal_hypersurface

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- The universal hypersurface is the zero scheme in the projective product, and its
map to the space of forms is its zero-scheme inclusion followed by the first projection. -/
theorem universalHypersurface_hom_eq :
    let PV := «def.parameter_space_of_cubics.projective_space_of_forms»
    let P5 := relativeProjOverComplex (MvPolynomial (Fin 6) ℂ)
      (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
    let U := «def.parameter_space_of_cubics.universal_hypersurface»
    let i : U.left ⟶ pullback PV.hom P5.hom := by
      dsimp only [U]
      unfold «def.parameter_space_of_cubics.universal_hypersurface»
      exact Scheme.IdealSheafData.subschemeι _
    U.hom = i ≫ pullback.fst PV.hom P5.hom := rfl

end HodgeAtoms
