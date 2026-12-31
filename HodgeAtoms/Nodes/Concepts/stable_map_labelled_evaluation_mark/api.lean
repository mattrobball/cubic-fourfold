module

public import HodgeAtoms.Nodes.Concepts.stable_map_labelled_evaluation_mark
import all HodgeAtoms.Nodes.Concepts.stable_map_labelled_evaluation_mark

public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj

namespace HodgeAtoms

universe u

variable {S Y U : Scheme.{u}} {sY : Y ⟶ S} {sU : U ⟶ S}

/-- The underlying morphism of the marking evaluation is the marked section followed by the
map and the projection to the target. -/
theorem markedMapMark_left (n : ℕ) (i : Fin n) (X : MarkedMapObject sY sU n) :
    (markedMapMark n i X).left =
      X.of.obj.curve.marking i ≫ X.of.obj.map ≫ pullback.fst sY sU := by
  rfl

end HodgeAtoms
