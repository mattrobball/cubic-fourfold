module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.parameter_space_of_cubics
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

/-- The scheme-theoretic fiber of the universal cubic over a smooth-cubic parameter point. -/
@[blueprint "cubic_fiber_x"]
noncomputable abbrev cubicFiberX
    (b : ComplexPoint (Over.mk
      («def.parameter_space_of_cubics».2.1.ι ≫ «def.parameter_space_of_cubics».1.hom))) :
    Over (Spec (CommRingCat.of ℂ)) :=
  Over.mk (pullback.snd «def.parameter_space_of_cubics».2.2.2 b.left)

end HodgeAtoms
