module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Basic

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- A morphism `i : F ⟶ Y` is the inclusion of a connected component of the fixed locus of the
torus action on `Y`: it is an equivariant closed immersion for the trivial action on `F`, and its
complex points are one connected component of the fixed points. -/
@[blueprint "is_torus_fixed_component"]
def IsTorusFixedComponent (Y F : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] (i : F.over ⟶ Y.over) : Prop :=
  letI : ModObj (T).X F.over := ModObj.trivialAction (T).X F.over
  IsClosedImmersion i.left ∧ IsModHom (T).X i ∧
    ∃ c : ConnectedComponents (MulAction.fixedPoints ℂˣ (ComplexPoint Y.over)),
      ∀ p : MulAction.fixedPoints ℂˣ (ComplexPoint Y.over),
        ConnectedComponents.mk p = c ↔ ∃ q : ComplexPoint F.over, Point.map i q = p.1

end HodgeAtoms
