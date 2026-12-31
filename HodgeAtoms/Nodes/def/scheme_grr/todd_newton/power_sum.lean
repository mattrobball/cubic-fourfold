module

public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.PowerSumSeries
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.PowerSumAlternatingSum
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassArbitraryRank.ChernPolynomial
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.PowerSumComplex
public import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.NewtonPolynomial
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassArbitraryRank.ChernCharacterLocallyFree
import StacksFrontier.AlgebraicGeometry.Chow.SplittingPrinciple.PowerSumNewton
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.NewtonPowerSum
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.PerfectTensorChernClasses
import StacksFrontier.AlgebraicGeometry.Chow.Bivariant.TotalChernClass
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.TotalChernWhitney
import HodgeAtoms.Nodes.«def».scheme_grr.todd_newton.trunc_power_sum
import HodgeAtoms.Nodes.«def».scheme_grr.self_intersection.commute_power_sum_total

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open scoped TensorProduct

universe u

namespace HodgeAtoms.SchemeGRR

/-- The Newton polynomial in the Chern classes of a module of constant rank is its power sum. -/
theorem chernPolynomialClassOfRank_rename_newtonMvPolynomial_eq_modulePowerSum
    (C : ChowSituation.{u}) {X : Scheme.{u}}
    (sX : X ⟶ C.S) [LocallyOfFiniteType sX] (E : X.Modules) (r : ℕ)
    [AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E r] (j : ℕ) :
    chernPolynomialClassOfRank C sX E r
      (MvPolynomial.rename (fun i : Fin r => some (Nat.succPNat i.val))
        (TauCeti.newtonMvPolynomial ℤ r j)) =
    modulePowerSum C sX E r inferInstance j := by
  have hΦX : ∀ o : Option ℕ+, chernPolynomialClassOfRank C sX E r (MvPolynomial.X o) =
      chernVariableOfRank C sX E r o := fun o => commEval_X _ o
  have hzero : ∀ i : ℕ+, r < (i : ℕ) →
      TotalChowClass.homComponent (i : ℕ) (totalChern C sX E r) = 0 := by
    intro i hi
    refine TotalChowClass.ext fun q => ?_
    rw [TotalChowClass.homComponent_apply]
    split_ifs with hq
    · subst hq
      exact totalChern_apply_of_lt C sX E r hi
    · rfl
  rcases j with _ | p
  · rw [TauCeti.newtonMvPolynomial_zero_right, modulePowerSum_zero]
    simp only [map_natCast, Int.cast_natCast, zsmul_eq_mul, mul_one]
  · rw [modulePowerSum_eq_chernPolynomialClassOfRank,
      AlgebraicGeometry.coe_powerSumChernPolynomial_succ,
      ← truncPowerSumPolynomial_eq_newtonMvPolynomial (Nat.succ_pos p)]
    have key : ∀ Q : MvPolynomial ℕ+ ℤ,
        chernPolynomialClassOfRank C sX E r
          (MvPolynomial.rename (fun i : Fin r => some (Nat.succPNat i.val))
            (MvPolynomial.aeval
              (fun i : ℕ+ => if h : (i : ℕ) ≤ r then
                (MvPolynomial.X ⟨(i : ℕ) - 1,
                  Nat.lt_of_lt_of_le (Nat.sub_lt i.pos one_pos) h⟩ :
                  MvPolynomial (Fin r) ℤ) else 0) Q)) =
        chernPolynomialClassOfRank C sX E r (MvPolynomial.rename some Q) := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C a =>
        simp only [MvPolynomial.aeval_C, ← MvPolynomial.C_eq_algebraMap,
          MvPolynomial.rename_C]
      | add Q₁ Q₂ ih₁ ih₂ =>
        simp only [map_add, ih₁, ih₂]
      | mul_X Q i ih =>
        simp only [map_mul, ih, MvPolynomial.aeval_X]
        split_ifs with hi
        · rw [MvPolynomial.rename_X, MvPolynomial.rename_X]
          congr 2
          congr 2
          have hi0 := i.pos
          apply Subtype.ext
          show (i : ℕ) - 1 + 1 = (i : ℕ)
          omega
        · simp only [map_zero, MvPolynomial.rename_X, hΦX,
            show chernVariableOfRank C sX E r (some i) = 0 from hzero i (by omega),
            mul_zero]
    exact key _

/-- The degree-`j` component of the power sum of a module of constant rank. -/
theorem componentAddHom_modulePowerSum_eq_powerSumClass (C : ChowSituation.{u})
    {X : Scheme.{u}} (sX : X ⟶ C.S) [LocallyOfFiniteType sX] (E : X.Modules)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} E] (r : ℕ)
    [AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E r] (j : ℕ) :
    TotalChowClass.componentAddHom C sX j (modulePowerSum C sX E r inferInstance j) =
      powerSumClassOfFiniteLocallyFree C sX E j := by
  have h1 : ∀ c : TotalChowClass C sX,
      TotalChowClass.componentAddHom C sX j c = c j := fun c => rfl
  rw [h1]
  simp only [powerSumClassOfFiniteLocallyFree]
  rw [powerSumOfFiniteLocallyFree_eq_powerSumTotal C sX E r j,
    powerSumTotal_eq_modulePowerSum C sX E r j]

end HodgeAtoms.SchemeGRR
