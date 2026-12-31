module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scheme_grr.operations
public import HodgeAtoms.Nodes.«def».scheme_grr.node_recursion
public import TauCeti.RingTheory.PowerSeries.MultiplicativeSequence
import HodgeAtoms.Nodes.«def».scheme_grr.recursion_product
import HodgeAtoms.Nodes.«def».scheme_grr.total_cap_zero
import HodgeAtoms.Nodes.«def».scheme_grr.todd_newton
import HodgeAtoms.Nodes.«def».scheme_grr.todd_newton.commute
import Mathlib.Tactic

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open Stacks.AlgebraicGeometry.SheafOfModules (IsFiniteLocallyFree IsFiniteLocallyFreeOfRank)
open Stacks.AlgebraicGeometry.ReflexiveModules
open scoped TensorProduct

universe u

namespace HodgeAtoms.SchemeGRR

variable (C : ChowSituation.{u}) {X : Scheme.{u}} (sX : X ⟶ C.S) [LocallyOfFiniteType sX]

/-- The product of the inverse Todd class of a bundle `N` and the `m`-th power of the Todd class of
a line bundle `L` satisfies a recursion through the Chern characters. -/
@[blueprint "scheme_grr.bundle_todd_recursion"]
theorem bundle_todd_recursion (N L : X.Modules) (r m : ℕ) [IsFiniteLocallyFree.{u, u, u} N]
    [IsFiniteLocallyFree.{u, u, u} L] [IsFiniteLocallyFreeOfRank.{u, u, u} N r]
    [IsFiniteLocallyFreeOfRank.{u, u, u} L 1]
    (T : ℕ → Module.End ℚ (DirectSum ℤ fun j : ℤ => ℚ ⊗[ℤ] chowGroup C sX j))
    (hT : ∀ k, T k = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
      totalCap C sX p.1 (chernEval C sX N
          ((bernoulli'PowerSeries ℚ)⁻¹.multiplicativeSequence r p.1)) *
        totalCap C sX p.2 (chernEval C sX L
          ((bernoulli'PowerSeries ℚ ^ m).multiplicativeSequence 1 p.2))) :
    T 0 = 1 ∧ ∀ k : ℕ, (k : ℚ) • T k = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
      (toddLog p.1 • ((p.1.factorial : ℚ) •
        ((m : ℚ) • rationalChowCap C (gysinSystemOfInvertible C) sX p.1
            (chernCharacterOfFiniteLocallyFree C sX L p.1) -
          rationalChowCap C (gysinSystemOfInvertible C) sX p.1
            (chernCharacterOfFiniteLocallyFree C sX N p.1)))) * T p.2 := by
  have q0 : PowerSeries.constantCoeff (bernoulli'PowerSeries ℚ) = 1 := by
    simp [bernoulli'PowerSeries]
  have q1 : PowerSeries.constantCoeff (bernoulli'PowerSeries ℚ)⁻¹ = 1 := by
    rw [PowerSeries.constantCoeff_inv, q0, inv_one]
  have q2 : PowerSeries.constantCoeff (bernoulli'PowerSeries ℚ ^ m) = 1 := by
    rw [map_pow, q0, one_pow]
  constructor
  · rw [hT, Finset.HasAntidiagonal.antidiagonal_zero, Finset.sum_singleton,
      totalCap_chernEval_zero C sX _ r _ q1, totalCap_chernEval_zero C sX _ 1 _ q2, mul_one]
  intro k
  have hA := toddNewton C sX N r _ q1 _ inv_todd_mul_toddLog
  have hB := toddNewton C sX L 1 _ q2 _ (todd_pow_mul_toddLog m)
  simp only [← smul_mul_assoc] at hA hB
  have hrec := recursion_product
    (fun k => totalCap C sX k (chernEval C sX N
      ((bernoulli'PowerSeries ℚ)⁻¹.multiplicativeSequence r k)))
    (fun k => totalCap C sX k (chernEval C sX L
      ((bernoulli'PowerSeries ℚ ^ m).multiplicativeSequence 1 k)))
    (fun j => (-toddLog j * j.factorial) • rationalChowCap C (gysinSystemOfInvertible C) sX j
      (chernCharacterOfFiniteLocallyFree C sX N j))
    (fun j => ((m : ℚ) * toddLog j * j.factorial) •
      rationalChowCap C (gysinSystemOfInvertible C) sX j
        (chernCharacterOfFiniteLocallyFree C sX L j)) hA hB (fun i j =>
    (chernCharacter_chernEval_commute C sX L N
      ((bernoulli'PowerSeries ℚ)⁻¹.multiplicativeSequence r j) i j).smul_left _) k
  rw [hT k, hrec]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hT p.2]
  refine congrArg (· * _) ?_
  module

end HodgeAtoms.SchemeGRR
