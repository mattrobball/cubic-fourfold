module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_universal_curve

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack


namespace StableMapUniversalCurve

variable {Y : SmoothProjectiveComplexVariety} {n : ℕ}
  {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}

/-- The universal curve `U`. -/
abbrev curve (U : StableMapUniversalCurve Y n β) : StackInGroupoids.{0} :=
  twoFibreProductStack U.p U.q


end StableMapUniversalCurve

end HodgeAtoms.Stack
