module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_universal_curve_public.curve

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack


namespace StableMapUniversalCurve

variable {Y : SmoothProjectiveComplexVariety} {n : ℕ}
  {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}


/-- The projection `π : U ⟶ M`. -/
abbrev proj (U : StableMapUniversalCurve Y n β) :
    StackInGroupoids.Hom U.curve (stableMapDMRealization Y n β).X :=
  TauCeti.Stack.twoFiberProduct.fst U.p U.q

end StableMapUniversalCurve

end HodgeAtoms.Stack
