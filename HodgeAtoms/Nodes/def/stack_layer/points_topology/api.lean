module

public import HodgeAtoms.Nodes.«def».stack_layer.points_topology
import all HodgeAtoms.Nodes.«def».stack_layer.points_topology

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Closedness in the point topology can be checked on all scheme charts. -/
theorem Points.isClosed_iff_ofScheme {F : SchemePresheaf.{u}} (C : Set (Points F)) :
    IsClosed C ↔ ∀ (U : Scheme.{u}) (a : yoneda.obj U ⟶ F),
      IsClosed ((fun x : U => Points.map a (schemePoint U x)) ⁻¹' C) := by
  rw [isClosed_iSup_iff]
  refine forall_congr' fun U => ?_
  rw [isClosed_iSup_iff]
  exact forall_congr' fun a => isClosed_coinduced

end HodgeAtoms.Stack
