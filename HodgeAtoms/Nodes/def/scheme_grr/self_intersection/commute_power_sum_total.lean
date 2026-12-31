module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.PowerSumComplex
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.PowerSumAlternatingSum
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.NewtonPowerSum
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.PowerSumSeries
public import StacksFrontier.AlgebraicGeometry.Chow.SplittingPrinciple.PowerSumNewton

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open Stacks.AlgebraicGeometry.RegularIdealSheaf
open scoped TensorProduct

universe u

namespace HodgeAtoms.SchemeGRR

/-- At constant rank, the two power-sum constructions agree: `powerSumTotal` (Chern-ring
evaluation) equals `modulePowerSum` (Newton recursion). Both satisfy Newton's recursion
`P_{p+1} = ∑_{j<p} (-1)^j c_{j+1} P_{p-j} + (-1)^p (p+1) c_{p+1}`. -/
theorem powerSumTotal_eq_modulePowerSum (C : ChowSituation.{u}) {X : Scheme.{u}} (sX : X ⟶ C.S)
    [LocallyOfFiniteType sX] (F : X.Modules) (r : ℕ)
    [hF : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} F r] (p : ℕ) :
    powerSumTotal C sX F r p = modulePowerSum C sX F r hF p := by
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    rcases p with _ | p
    · rw [powerSumTotal_zero]
      have h0 : modulePowerSum C sX F r hF 0 = ((r : ℤ) • (1 : TotalChowClass C sX)) :=
        AlgebraicGeometry.newtonPowerSum_zero _ _
      rw [h0, zsmul_one]
      norm_cast
    · have hmod : modulePowerSum C sX F r hF (p + 1) =
          AlgebraicGeometry.newtonPowerSum ((r : ℤ) • (1 : TotalChowClass C sX))
            (fun i : ℕ+ => TotalChowClass.homComponent (i : ℕ) (totalChern C sX F r)) (p + 1) :=
        rfl
      rw [hmod, AlgebraicGeometry.newtonPowerSum_succ,
        powerSumTotal_of_ne_zero C sX F r (Nat.succ_ne_zero p),
        AlgebraicGeometry.powerSumEval_succ]
      push_cast
      congr 1
      · refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        have hne : p - j ≠ 0 := by omega
        have ihj := ih (p - j) (by omega)
        rw [show ((AlgebraicGeometry.powerSumEval (chernSeq C sX F r) (p - j) :
              chernRing C sX) : TotalChowClass C sX) = powerSumTotal C sX F r (p - j) from
            (powerSumTotal_of_ne_zero C sX F r hne).symm, ihj]
        rfl

end HodgeAtoms.SchemeGRR
