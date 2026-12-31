module
import HodgeAtoms.Nodes.«def».scheme_grr.projection_first_chern_power_cap

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scheme_grr.operations.api
public import TauCeti.RingTheory.PowerSeries.MultiplicativeSequence
public import StacksFrontier.AlgebraicGeometry.Chow.RationalIntersection.GysinChernCharacter
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassArbitraryRank.ChernPolynomial
import StacksFrontier.AlgebraicGeometry.Chow.RationalIntersection.ChernCharacterMultiplicative
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.TwistFormula
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.PerfectTwist
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassArbitraryRank.TotalChernClass
import StacksFrontier.AlgebraicGeometry.Chow.BivariantLemmas.LocalizedGradingAlgebra
import StacksFrontier.AlgebraicGeometry.WeilDeRham.FieldBaseChangeChow

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open Stacks.AlgebraicGeometry.RegularIdealSheaf
open scoped TensorProduct
open PowerSeries

universe u

namespace HodgeAtoms.SchemeGRR

/-- The degree-`j` Todd cap of an invertible module is the `j`-th power of the
first Chern class cap, scaled by the `j`-th coefficient of the power series. -/
theorem projectionToddCap (C : ChowSituation.{u}) {X : Scheme.{u}} (sX : X ⟶ C.S)
    [LocallyOfFiniteType sX] (L : X.Modules)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} L]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    (b : PowerSeries ℚ) (j : ℕ) :
    totalCap C sX j (chernEval C sX L (b.multiplicativeSequence 1 j)) =
      coeff j b • (rationalChowCap C (gysinSystemOfInvertible C) sX 1
        ((1 : ℚ) ⊗ₜ[ℤ] GenuineChern.firstChernClass C sX L)) ^ j := by
  by_cases ha : coeff j b = 0
  · have hP : b.multiplicativeSequence 1 j = 0 := by
      rw [PowerSeries.multiplicativeSequence_one_left, ha]
      simp
    have hce : chernEval C sX L (0 : MvPolynomial (Fin 1) ℚ) = 0 := by
      rw [chernEval_eq]
      simp
    rw [hP, hce, ha, totalCap_eq]
    simp only [map_zero, zero_smul]
  · classical
    have hmono : (MvPolynomial.C (coeff j b) * MvPolynomial.X (0 : Fin 1) ^ j :
          MvPolynomial (Fin 1) ℚ) =
        MvPolynomial.monomial (Finsupp.single (0 : Fin 1) j) (coeff j b) := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]
    have hce : chernEval C sX L (b.multiplicativeSequence 1 j) =
        (coeff j b) ⊗ₜ[ℤ] (TotalChowClass.firstChernTotal C sX L ^ j) := by
      rw [PowerSeries.multiplicativeSequence_one_left, chernEval_eq, hmono,
        MvPolynomial.support_monomial, ite_eq_right ha, Finset.sum_singleton]
      have hcoeff : (MvPolynomial.monomial (Finsupp.single (0 : Fin 1) j)
            (coeff j b)).coeff (Finsupp.single (0 : Fin 1) j) = coeff j b := by simp
      have hmap : (Finsupp.single (0 : Fin 1) j).mapDomain
            (fun i => some (Nat.succPNat i.val)) =
          Finsupp.single (some (1 : ℕ+)) j := by
        rw [Finsupp.mapDomain_single]
        rfl
      have hpow : chernPolynomialClass C sX L (MvPolynomial.X (some (1 : ℕ+)) ^ j) =
          TotalChowClass.firstChernTotal C sX L ^ j := by
        letI := AlgebraicGeometry.SheafOfModules.isFiniteLocallyFreeOfRank_one_of_isInvertible X L
        rw [map_pow, chernPolynomialClass_X_some, totalChernClassOfModule_eq_totalChern C sX L 1]
        exact congrArg (· ^ j)
          (TotalChowClass.firstChernTotal_eq_homComponent_totalChern C sX L).symm
      rw [hcoeff, hmap, ← MvPolynomial.X_pow_eq_monomial, hpow]
    rw [hce, totalCap_tmul]
    have hcomp : TotalChowClass.componentAddHom C sX j
          (TotalChowClass.firstChernTotal C sX L ^ j) =
        (TotalChowClass.firstChernTotal C sX L ^ j) j := rfl
    rw [hcomp]
    exact projectionFirstChernPowerCap C sX j (coeff j b) L

end HodgeAtoms.SchemeGRR
