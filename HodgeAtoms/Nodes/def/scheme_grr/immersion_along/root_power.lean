module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scheme_grr.operations
public import TauCeti.RingTheory.PowerSeries.MultiplicativeSequence
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.RingTheory.PowerSeries.Inverse

public import StacksFrontier.AlgebraicGeometry.Chow.LocalizedChern.RegularImmersionDeformationChernQ


public import StacksFrontier.AlgebraicGeometry.Chow.SplittingPrinciple.ExteriorPowerChernClasses
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassArbitraryRank.BivariantChernCharacter

import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.SplittingPrinciplePerfect
import StacksFrontier.AlgebraicGeometry.Chow.SplittingPrinciple.TensorPowerSums
import StacksFrontier.AlgebraicGeometry.Chow.SplittingPrinciple.NewtonAdditivity
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.ComplexPowerSum
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.PowerSumSeries
public noncomputable section
open Stacks.ProjectiveCompletion

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open Stacks.AlgebraicGeometry.RegularIdealSheaf Stacks.AlgebraicGeometry.ReflexiveModules
open scoped TensorProduct

universe u

namespace HodgeAtoms.SchemeGRR

attribute [local instance 10000] HasDerivedCategory.standard

/-- A bundle whose total Chern class is a product of linear factors has power sums equal to the sums of the corresponding powers of the roots, including degree zero when the number of factors equals the rank. -/
theorem powerSumOfChowRoots (C : ChowSituation.{u}) {U : Scheme.{u}} (sU : U ⟶ C.S)
    [LocallyOfFiniteType sU] (E : U.Modules) (d : ℕ)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} E d]
    {ι : Type} (s : Finset ι) (hs : s.card = d) (t : ι → chernBicommutant C sU)
    (ht : ∀ i, (t i : TotalChowClass C sU).IsHomogeneous 1)
    (hc : totalChern C sU E d =
      ((∏ i ∈ s, (1 + t i) : chernBicommutant C sU) : TotalChowClass C sU)) (p : ℕ) :
    powerSumTotal C sU E d p =
      ((∑ i ∈ s, t i ^ p : chernBicommutant C sU) : TotalChowClass C sU) := by
  -- The power sums satisfy Newton's recursion for `totalChern`.
  have hP : ∀ q : ℕ, powerSumTotal C sU E d (q + 1) =
      ∑ j ∈ Finset.range q, ((-1 : ℤ) ^ j) •
          (TotalChowClass.homComponent (j + 1) (totalChern C sU E d) *
            powerSumTotal C sU E d (q - j)) +
        ((-1 : ℤ) ^ q * ((q : ℤ) + 1)) •
          TotalChowClass.homComponent (q + 1) (totalChern C sU E d) :=
    isNewtonPowerSums_powerSumTotal C sU E d
  -- The Newton components satisfy the same recursion.
  have hQ : ∀ q : ℕ, (totalChern C sU E d).newtonComponents (q + 1) =
      ∑ j ∈ Finset.range q, ((-1 : ℤ) ^ j) •
          (TotalChowClass.homComponent (j + 1) (totalChern C sU E d) *
            (totalChern C sU E d).newtonComponents (q - j)) +
        ((-1 : ℤ) ^ q * ((q : ℤ) + 1)) •
          TotalChowClass.homComponent (q + 1) (totalChern C sU E d) := by
    intro q
    exact newtonPowerSum_succ_zsmul (0 : TotalChowClass C sU)
      (fun i : ℕ+ => TotalChowClass.homComponent (i : ℕ) (totalChern C sU E d)) q
  -- Hence they agree in positive degrees; the recursion only uses positive indices.
  have key : ∀ k n : ℕ, n ≤ k → 0 < n →
      powerSumTotal C sU E d n = (totalChern C sU E d).newtonComponents n := by
    intro k
    induction k with
    | zero =>
      intro n h1 h2
      exact absurd h2 (by omega)
    | succ k ihk =>
      intro n hkn hn
      obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
      rw [hP p, hQ p]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [ihk (p - j) (by omega) (by omega)]
  have hident : ∀ n : ℕ, 0 < n →
      powerSumTotal C sU E d n = (totalChern C sU E d).newtonComponents n :=
    fun n hn => key n n le_rfl hn
  -- The Newton components of a product of linear factors are the sums of root powers.
  have hprod : ∀ (s' : Finset ι) (p : ℕ), 0 < p →
      (((∏ i ∈ s', (1 + t i) : chernBicommutant C sU) : TotalChowClass C sU)).newtonComponents p =
        ((∑ i ∈ s', t i ^ p : chernBicommutant C sU) : TotalChowClass C sU) := by
    classical
    intro s'
    refine Finset.induction_on s' ?_ ?_
    · intro p hp
      simp [TotalChowClass.newtonComponents_one]
    · intro a s' ha ih p hp
      have hd0 : TotalChowClass.homComponent 0
          ((∏ i ∈ s', (1 + t i) : chernBicommutant C sU) : TotalChowClass C sU) = 1 := by
        rw [homPart_coe_prod_one_add s' t ht 0]
        simp [Finset.powersetCard_zero]
      have hc0 : TotalChowClass.homComponent 0 (1 + (t a : TotalChowClass C sU)) = 1 := by
        rw [TotalChowClass.homComponent_one_add_of_isHomogeneous_one (ht a) 0]
        simp
      have hcomm : ∀ i j : ℕ, Commute
          (TotalChowClass.homComponent i (1 + (t a : TotalChowClass C sU)))
          (TotalChowClass.homComponent j
            ((∏ k ∈ s', (1 + t k) : chernBicommutant C sU) : TotalChowClass C sU)) := by
        intro i j
        have h1 : (1 + (t a : TotalChowClass C sU)) =
            ((∏ k ∈ ({a} : Finset ι), (1 + t k) : chernBicommutant C sU) :
              TotalChowClass C sU) := by
          rw [Finset.prod_singleton]
          simp
        rw [h1, homPart_coe_prod_one_add ({a} : Finset ι) t ht i,
          homPart_coe_prod_one_add s' t ht j]
        have hmul : ((∑ T ∈ ({a} : Finset ι).powersetCard i, ∏ k ∈ T, t k :
              chernBicommutant C sU) *
            (∑ T ∈ s'.powersetCard j, ∏ k ∈ T, t k : chernBicommutant C sU)) =
            (∑ T ∈ s'.powersetCard j, ∏ k ∈ T, t k : chernBicommutant C sU) *
            (∑ T ∈ ({a} : Finset ι).powersetCard i, ∏ k ∈ T, t k :
              chernBicommutant C sU) := mul_comm _ _
        have h2 := congrArg (fun z : chernBicommutant C sU => (z : TotalChowClass C sU)) hmul
        push_cast at h2
        push_cast
        exact h2
      have hcoe : ((∏ i ∈ insert a s', (1 + t i) : chernBicommutant C sU) :
            TotalChowClass C sU) =
          (1 + (t a : TotalChowClass C sU)) *
            ((∏ i ∈ s', (1 + t i) : chernBicommutant C sU) : TotalChowClass C sU) := by
        rw [Finset.prod_insert ha]
        push_cast
        rfl
      rw [hcoe, TotalChowClass.newtonComponents_mul hc0 hd0 hcomm p,
        TotalChowClass.newtonComponents_one_add_of_isHomogeneous_one (ht a) p hp, ih p hp,
        Finset.sum_insert ha]
      push_cast
      rfl
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · rw [powerSumTotal_zero C sU E d]
    simp [Finset.sum_const, hs]
  · rw [hident p hp, hc]
    exact hprod s p hp

end HodgeAtoms.SchemeGRR
