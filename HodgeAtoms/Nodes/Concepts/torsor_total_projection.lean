module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.torsor_total_space_cartesian_square

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The projections from the total schemes of `G`-torsors to their bases.
Naturality uses the Cartesian square of a Grothendieck construction arrow,
whose fibre component is a morphism to the pullback of the target torsor. -/
@[blueprint "torsor_total_projection"]
def torsorTotalProjection {S : Scheme.{u}} (G : Grp (Over S)) :
    torsorTotalSpace G ⋙ Mod.forget (D := Over S) G.X ⟶
      Pseudofunctor.CoGrothendieck.forget (quotientSlice G.X (Over.mk (𝟙 S))) where
  app x := (show QuotientStackObj G.X (Over.mk (𝟙 S)) x.base from x.fiber).π
  naturality x y (m : Pseudofunctor.CoGrothendieck.Hom x y) :=
    (torsorTotalSpaceCartesianSquare G m).w

end HodgeAtoms.Stack
