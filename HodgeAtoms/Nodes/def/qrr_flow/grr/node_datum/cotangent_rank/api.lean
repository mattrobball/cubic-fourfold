module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_datum
import all HodgeAtoms.Nodes.«def».qrr_flow.grr.node_datum

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms

open Stack

set_option backward.isDefEq.respectTransparency false

local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))

/-- A bundle realizing the cotangent line at a marking has rank one. -/
theorem QrrFlowGRRCotangentBundle.rank_one {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : H₂(Y)} {i : Fin n} {L : StackFiniteLocallyFreeModule (stableMapDMRealization Y n β).X}
    (h : QrrFlowGRRCotangentBundle Y n β i L) : ∀ x t, (L.pullback x).rank t = 1 :=
  h.1

end HodgeAtoms
