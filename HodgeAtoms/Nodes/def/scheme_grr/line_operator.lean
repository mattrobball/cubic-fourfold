module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scheme_grr.operations

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open scoped TensorProduct

universe u

namespace HodgeAtoms.SchemeGRR

/-- The first Chern class of a line bundle as an endomorphism of rational Chow groups. -/
@[blueprint "scheme_grr.line_operator"]
def lineCap (C : ChowSituation.{u}) {X : Scheme.{u}} (sX : X ⟶ C.S) [LocallyOfFiniteType sX]
    (L : X.Modules) [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} L] :
    Module.End ℚ (DirectSum ℤ fun j : ℤ => ℚ ⊗[ℤ] chowGroup C sX j) :=
  totalCap C sX 1 (chernEval C sX L (MvPolynomial.X (0 : Fin 1)))

end HodgeAtoms.SchemeGRR
