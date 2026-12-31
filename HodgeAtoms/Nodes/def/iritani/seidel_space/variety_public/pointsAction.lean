module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AffineSpace
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.SeidelVariety
import HodgeConjecture.Lemmas.AlgebraicTopology.LocalHomology.SphereSimplicialHomology

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open AlgebraicTopology.Singular
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj AlgebraicGeometry

namespace HodgeAtoms

attribute [local instance high] SubMulAction.mulAction

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))






section

variable {k : ℤ} {Y : SmoothProjectiveComplexVariety} [MulAction ℂˣ (ComplexPoint Y.over)]
  (E : SeidelVariety k Y)

/-- The action of `T × ℂˣ` on the complex points of a Seidel variety. -/
abbrev SeidelVariety.pointsAction : MulAction (Bool → ℂˣ) (ComplexPoint E.variety.over) :=
  E.points.symm.toEquiv.mulAction (Bool → ℂˣ)







end

end HodgeAtoms
