module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.torsor_total_projection

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- A natural morphism between diagrams of torsors gives a Cartesian
square of diagrams of schemes over the base. -/
@[blueprint "torsor_diagram_cartesian_square"]
theorem torsorDiagramCartesianSquare {S : Scheme.{u}} (G : Grp (Over S))
    {D : Type*} [Category* D] {P Q : D ⥤ (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck}
    (a : P ⟶ Q) :
    IsPullback (Functor.whiskerRight a (torsorTotalSpace G ⋙ Mod.forget (D := Over S) G.X))
      (Functor.whiskerLeft P (torsorTotalProjection G))
      (Functor.whiskerLeft Q (torsorTotalProjection G))
      (Functor.whiskerRight a (Pseudofunctor.CoGrothendieck.forget _)) :=
  IsPullback.of_forall_isPullback_app (fun x => torsorTotalSpaceCartesianSquare G (a.app x))

end HodgeAtoms.Stack
