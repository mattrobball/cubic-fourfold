module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scheme_grr.line_operator
import all HodgeAtoms.Nodes.«def».scheme_grr.line_operator

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open scoped TensorProduct

universe u

namespace HodgeAtoms.SchemeGRR

theorem lineCap_eq (C : ChowSituation.{u}) {X : Scheme.{u}} (sX : X ⟶ C.S)
    [LocallyOfFiniteType sX] (L : X.Modules)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} L] :
    lineCap C sX L = totalCap C sX 1 (chernEval C sX L (MvPolynomial.X (0 : Fin 1))) := by
  rw [lineCap]

end HodgeAtoms.SchemeGRR
