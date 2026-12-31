module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import Mathlib.AlgebraicGeometry.FunctionField

public section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

/-- The rank of a vector bundle on an integral scheme is its rank at the generic point. -/
@[blueprint "rank_constant_on_integral_scheme"]
theorem isConstantRank_rank_genericPoint {Y : Scheme.{0}} [IsIntegral Y]
    (V : FiniteLocallyFreeSheaf Y) :
    FiniteLocallyFreeSheaf.isConstantRank Y (V.rank (genericPoint Y)) V :=
  (FiniteLocallyFreeSheaf.isConstantRank_iff _ _).2 fun y =>
    V.rank.isLocallyConstant.apply_eq_of_preconnectedSpace y (genericPoint Y)

end HodgeAtoms
