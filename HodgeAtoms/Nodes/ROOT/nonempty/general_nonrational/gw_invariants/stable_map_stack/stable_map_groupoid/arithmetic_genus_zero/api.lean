module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.arithmetic_genus_zero

public section

open AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms

/-- The arithmetic genus is one minus the Euler characteristic of the structure sheaf. -/
theorem arithmeticGenus_eq_one_sub (K : Type) [Field K] (D : Scheme.{0})
    [D.Over (Spec (.of K))] [IsProper (D ↘ Spec (.of K))] (hdim : topologicalKrullDim D ≤ 1) :
    arithmeticGenus K D hdim =
      1 - Scheme.Modules.eulerCharBelow K D (SheafOfModules.unit D.ringCatSheaf) 2 :=
  rfl

end HodgeAtoms
