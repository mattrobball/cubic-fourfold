module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AffineSpace
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.pointsAction
import HodgeConjecture.Lemmas.AlgebraicTopology.LocalHomology.SphereSimplicialHomology
import Mathlib.Algebra.Divisibility.Prod
import Mathlib.Algebra.Lie.Prod
import Mathlib.Algebra.Module.Torsion.Prod
import Mathlib.Algebra.Order.Ring.Prod
import Mathlib.Algebra.Order.Star.Prod
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.CategoryTheory.Bicategory.Product
import Mathlib.CategoryTheory.Discrete.SumsProducts
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Topology.Order.LowerUpperTopology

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


/-- The action on the complex points of a Seidel variety is continuous. -/
theorem SeidelVariety.pointsAction_continuousSMul [ContinuousSMul ℂˣ (ComplexPoint Y.over)] :
    letI := E.pointsAction
    ContinuousSMul (Bool → ℂˣ) (ComplexPoint E.variety.over) :=
  letI := E.pointsAction
  letI := seidelSpaceAction_continuousSMul k (ComplexPoint Y.over)
  ⟨E.points.continuous.comp (continuous_fst.smul (E.points.symm.continuous.comp continuous_snd))⟩






end

end HodgeAtoms
