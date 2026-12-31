module

public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
import all HodgeAtoms.Nodes.«def».stack_layer.genus_zero

public section

open AlgebraicGeometry CategoryTheory Limits
open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms.Stack

/-- Vanishing of structure sheaf cohomology on a geometric fibre of a genus-zero family. -/
theorem GenusZero.cohomology_fiber {X S : Scheme.{u}} {π : X ⟶ S} (h : GenusZero π)
    (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S) :
    Subsingleton (Cohomology (SheafOfModules.unit (pullback π s).ringCatSheaf) 1) :=
  h K s

end HodgeAtoms.Stack
