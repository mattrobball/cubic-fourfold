module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.smooth_fiber_locus.proper
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.smooth_fiber_locus.flat
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.smooth_fiber_locus.open_of_proper_flat
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.universal_hypersurface_public.universal_hypersurface

public section

@[blueprint "def.parameter_space_of_cubics.smooth_fiber_locus"]
theorem «def.parameter_space_of_cubics.smooth_fiber_locus» :
    let π := «def.parameter_space_of_cubics.universal_hypersurface».hom
    IsOpen
      {y : «def.parameter_space_of_cubics.projective_space_of_forms».left |
        AlgebraicGeometry.Smooth (π.fiberToSpecResidueField y)} := by
  let π := «def.parameter_space_of_cubics.universal_hypersurface».hom
  have hproperfp := «def.parameter_space_of_cubics.smooth_fiber_locus.proper»
  have hprops := Classical.choose_spec hproperfp
  have hflat : AlgebraicGeometry.Flat π := by
    exact «def.parameter_space_of_cubics.smooth_fiber_locus.flat»
  exact @«def.parameter_space_of_cubics.smooth_fiber_locus.open_of_proper_flat»
    _ _ π hprops.2.2.1 hflat hprops.2.2.2
