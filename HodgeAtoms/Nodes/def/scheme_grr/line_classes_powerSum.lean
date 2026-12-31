module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassArbitraryRank.BivariantPowerSum
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassArbitraryRank.BivariantPowerSumShortExact
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.PowerSumComplex
import HodgeAtoms.Nodes.«def».scheme_grr.self_intersection.commute_power_sum

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open scoped TensorProduct

universe u

namespace HodgeAtoms.SchemeGRR

variable (C : ChowSituation.{u}) {X : Scheme.{u}} (sX : X ⟶ C.S) [LocallyOfFiniteType sX]

/-- For a module of constant rank, the Newton power sum `modulePowerSum` is the power sum
`powerSumTotal` of Stacks 0F9B. -/
theorem modulePowerSum_eq_powerSumTotal (F : X.Modules) (r : ℕ)
    [hF : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} F r] (p : ℕ) :
    modulePowerSum C sX F r hF p = powerSumTotal C sX F r p := by
  -- In the ring of Chern classes, Newton's recursion is the power sum evaluation.
  have hbridge : ∀ q : ℕ, q ≠ 0 →
      AlgebraicGeometry.newtonPowerSum (r : chernRing C sX)
          (fun i : ℕ+ => chernSeq C sX F r (i : ℕ)) q =
        AlgebraicGeometry.powerSumEval (chernSeq C sX F r) q := by
    intro q
    induction q using Nat.strong_induction_on with
    | _ q ih =>
      intro hq
      obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq
      rw [AlgebraicGeometry.newtonPowerSum_succ, AlgebraicGeometry.powerSumEval_succ]
      congr 1
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hjp : j < p := Finset.mem_range.mp hj
        have hlt : p - j < p + 1 := by omega
        have hne : p - j ≠ 0 := by omega
        rw [ih (p - j) hlt hne]
        simp only [Nat.succPNat_coe]
  -- Transport along the inclusion of the ring of Chern classes.
  have hmap : ∀ q : ℕ, q ≠ 0 →
      AlgebraicGeometry.newtonPowerSum ((r : ℤ) • (1 : TotalChowClass C sX))
          (fun i : ℕ+ => TotalChowClass.homComponent (i : ℕ) (totalChern C sX F r)) q =
        ((AlgebraicGeometry.powerSumEval (chernSeq C sX F r) q : chernRing C sX) :
          TotalChowClass C sX) := by
    intro q hq
    have h := AlgebraicGeometry.map_newtonPowerSum (Subring.subtype (chernRing C sX))
      (r : chernRing C sX) (fun i : ℕ+ => chernSeq C sX F r (i : ℕ)) q
    rw [hbridge q hq] at h
    have h2 : AlgebraicGeometry.newtonPowerSum ((r : ℤ) • (1 : TotalChowClass C sX))
          (fun i : ℕ+ => TotalChowClass.homComponent (i : ℕ) (totalChern C sX F r)) q =
        AlgebraicGeometry.newtonPowerSum
          ((Subring.subtype (chernRing C sX)) (r : chernRing C sX))
          (fun i : ℕ+ => (Subring.subtype (chernRing C sX)) (chernSeq C sX F r (i : ℕ))) q :=
      AlgebraicGeometry.newtonPowerSum_eq_of_pos _ _ _ _ (Nat.pos_of_ne_zero hq)
    exact h2.trans h.symm
  rcases eq_or_ne p 0 with rfl | hp
  · rw [modulePowerSum_zero, powerSumTotal_zero]
    simp
  · rw [modulePowerSum, powerSumTotal_of_ne_zero C sX F r hp]
    exact hmap p hp

/-- The Chern character of a finite locally free module, defined from the power sums
`powerSumOfFiniteLocallyFree`, is the component `moduleChernCharacterComponent`. -/
theorem chernCharacterOfFiniteLocallyFree_eq_moduleChernCharacterComponent (E : X.Modules)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} E] (k : ℕ) :
    chernCharacterOfFiniteLocallyFree C sX E k =
      moduleChernCharacterComponent C sX E k := by
  rw [chernCharacterOfFiniteLocallyFree, moduleChernCharacterComponent,
    powerSumClassOfFiniteLocallyFree, modulePowerSumComponentArbitraryRank_eq,
    powerSumOfFiniteLocallyFree_eq_modulePowerSumArbitraryRank]

end HodgeAtoms.SchemeGRR
