module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AffineSpace
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.pointsAction_continuousSMul
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback
import HodgeConjecture.Lemmas.AlgebraicTopology.LocalHomology.SphereSimplicialHomology
public import Mathlib.Algebra.Category.ModuleCat.Simple
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
public import Mathlib.Condensed.Discrete.Characterization
public import Mathlib.Topology.ContinuousMap.Lattice
public import Mathlib.Topology.ContinuousMap.LocallyConvex
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.ContinuousMap.StarOrdered
public import Mathlib.Topology.MetricSpace.Ultra.ContinuousMaps
public import Mathlib.Topology.Metrizable.ContinuousMap
public import TauCeti.Algebra.Homology.Monoidal.Braiding

public noncomputable section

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




/-- Equivariant classes of the Seidel space as equivariant classes of the complex points of the
Seidel variety. -/
def SeidelVariety.classes [ContinuousSMul ℂˣ (ComplexPoint Y.over)] :
    letI := E.pointsAction
    torusBorelCohomology Bool (SeidelSpace k (ComplexPoint Y.over)) →ₐ[ℂ]
      torusBorelCohomology Bool (ComplexPoint E.variety.over) :=
  letI := E.pointsAction
  letI := E.pointsAction_continuousSMul
  letI := seidelSpaceAction_continuousSMul k (ComplexPoint Y.over)
  torusBorelPullback (MonoidHom.id (Bool → ℂˣ)) continuous_id
    ⟨E.points.symm, E.points.symm.continuous⟩
    (fun t x => E.points.symm_apply_apply (t • E.points.symm x))




end

end HodgeAtoms
