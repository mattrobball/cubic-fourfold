module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.PowerSumComplex
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassArbitraryRank.BivariantPowerSum
import HodgeAtoms.Nodes.«def».scheme_grr.self_intersection.commute_power_sum_total

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open Stacks.AlgebraicGeometry.RegularIdealSheaf
open scoped TensorProduct

universe u

namespace HodgeAtoms.SchemeGRR

/-- The two arbitrary-rank power sums agree: `powerSumOfFiniteLocallyFree` (glued from
`powerSumTotal` over the rank loci) equals `modulePowerSumArbitraryRank` (glued from
`modulePowerSum`), by the constant-rank identification on every rank locus. -/
theorem powerSumOfFiniteLocallyFree_eq_modulePowerSumArbitraryRank (C : ChowSituation.{u})
    {X : Scheme.{u}} (sX : X ⟶ C.S) [LocallyOfFiniteType sX] (F : X.Modules)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} F] (p : ℕ) :
    powerSumOfFiniteLocallyFree C sX F p = modulePowerSumArbitraryRank C sX F p := by
  refine eq_modulePowerSumArbitraryRank_of_res_eq C sX F p fun r => ?_
  haveI := isFiniteLocallyFreeOfRank_pullback_rankLocus F r
  rw [res_powerSumOfFiniteLocallyFree_of_rank C sX F (rankLocus F r).ι rfl r p]
  exact powerSumTotal_eq_modulePowerSum C _ _ r p

end HodgeAtoms.SchemeGRR
