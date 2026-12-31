module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scheme_grr.line_operator
public import TauCeti.RingTheory.PowerSeries.MultiplicativeSequence
import HodgeAtoms.Nodes.«def».scheme_grr.operations.api
import HodgeAtoms.Nodes.«def».scheme_grr.line_classes_cap
import HodgeAtoms.Nodes.«def».scheme_grr.line_classes_powerSum
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassArbitraryRank.DualChernCharacter
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassArbitraryRank.TotalChernClass
import StacksFrontier.AlgebraicGeometry.Chow.RationalIntersection.ChernCharacterVectorBundle
import StacksFrontier.AlgebraicGeometry.Chow.SplittingPrinciple.TensorPowerSums
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Rank
import StacksFrontier.AlgebraicGeometry.WeilDeRham.FieldBaseChangeChow

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open Stacks.AlgebraicGeometry.ReflexiveModules
open scoped TensorProduct

universe u

namespace HodgeAtoms.SchemeGRR

variable (C : ChowSituation.{u}) {X : Scheme.{u}} (sX : X ⟶ C.S) [LocallyOfFiniteType sX]

/-- The multiplicative class of a line bundle attached to a power series is its value at the
first Chern class. -/
@[blueprint "scheme_grr.line_multiplicative"]
theorem totalCap_chernEval_line (L : X.Modules)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} L]
    (Q : PowerSeries ℚ) (k : ℕ) :
    totalCap C sX k (chernEval C sX L (Q.multiplicativeSequence 1 k)) =
      PowerSeries.coeff k Q • lineCap C sX L ^ k := by
  have hcap := cap_pow_firstChern C sX L (PowerSeries.coeff k Q) k
  have hline := lineCap_eq_cap C sX L
  rw [PowerSeries.multiplicativeSequence_one_left, chernEval_C_mul_X_pow, totalCap_tmul, hline]
  exact hcap

/-- The Chern character of a line bundle in degree `k` is `c_1^k / k!`. -/
@[blueprint "scheme_grr.line_chern_character"]
theorem chernCharacter_line (L : X.Modules)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} L]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} L 1] (k : ℕ) :
    rationalChowCap C (gysinSystemOfInvertible C) sX k
        (chernCharacterOfFiniteLocallyFree C sX L k) =
      ((k.factorial : ℚ)⁻¹) • lineCap C sX L ^ k := by
  have hcap := cap_pow_firstChern C sX L ((k.factorial : ℚ)⁻¹) k
  have hline := lineCap_eq_cap C sX L
  rw [chernCharacterOfFiniteLocallyFree, powerSumClassOfFiniteLocallyFree,
    powerSumOfFiniteLocallyFree_eq_powerSumTotal C sX L 1 k, powerSumTotal_of_rank_one,
    ← totalChernClassOfModule_eq_totalChern C sX L 1, hline]
  exact hcap

/-- The Chern character of the dual bundle in degree `k` is changed by the sign `(-1)^k`. -/
@[blueprint "scheme_grr.dual_chern_character"]
theorem chernCharacter_dual (E : X.Modules)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} E]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} (dualSheaf E)]
    (k : ℕ) :
    rationalChowCap C (gysinSystemOfInvertible C) sX k
        (chernCharacterOfFiniteLocallyFree C sX (dualSheaf E) k) =
      ((-1 : ℚ) ^ k) • rationalChowCap C (gysinSystemOfInvertible C) sX k
        (chernCharacterOfFiniteLocallyFree C sX E k) := by
  rw [chernCharacterOfFiniteLocallyFree_eq_moduleChernCharacterComponent,
    chernCharacterOfFiniteLocallyFree_eq_moduleChernCharacterComponent]
  have hdual : moduleChernCharacterComponent C sX (dualSheaf E) k =
      ((-1 : ℤ) ^ k) • moduleChernCharacterComponent C sX E k :=
    moduleChernCharacterComponent_dualSheaf C sX E k
  rw [hdual, map_zsmul, ← Int.cast_smul_eq_zsmul (R := ℚ)]
  push_cast
  rfl

/-- The Chern character of the structure sheaf is one in degree zero and zero elsewhere. -/
@[blueprint "scheme_grr.unit_chern_character"]
theorem chernCharacter_unit
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u}
      (SheafOfModules.unit X.ringCatSheaf : X.Modules)] (k : ℕ) :
    rationalChowCap C (gysinSystemOfInvertible C) sX k
        (chernCharacterOfFiniteLocallyFree C sX (SheafOfModules.unit X.ringCatSheaf : X.Modules) k) =
      if k = 0 then 1 else 0 := by
  have hch : ∀ k : ℕ, chernCharacterOfFiniteLocallyFree C sX
        (SheafOfModules.unit X.ringCatSheaf : X.Modules) k =
      ((k.factorial : ℚ)⁻¹) ⊗ₜ[ℤ] powerSumOfFiniteLocallyFree C sX
        (SheafOfModules.unit X.ringCatSheaf : X.Modules) k k := fun k => rfl
  by_cases hk : k = 0
  · subst hk
    rw [ite_eq_left rfl, hch]
    have := Stacks.AlgebraicGeometry.SheafOfModules.isFiniteLocallyFreeOfRank_unit X
    have hps : powerSumOfFiniteLocallyFree C sX
          (SheafOfModules.unit X.ringCatSheaf : X.Modules) 0 = 1 :=
      calc powerSumOfFiniteLocallyFree C sX
            (SheafOfModules.unit X.ringCatSheaf : X.Modules) 0
          = powerSumTotal C sX (SheafOfModules.unit X.ringCatSheaf : X.Modules) 1 0 :=
            powerSumOfFiniteLocallyFree_eq_powerSumTotal C sX _ 1 0
        _ = ((1 : ℕ) : TotalChowClass C sX) := powerSumTotal_zero C sX _ 1
        _ = 1 := Nat.cast_one
    rw [hps]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one]
    exact Stacks.WeilDeRham.rationalChowCap_one_zero C sX
  · rw [ite_eq_right hk, hch]
    have := Stacks.AlgebraicGeometry.SheafOfModules.isFiniteLocallyFreeOfRank_unit X
    have h0 := powerSumOfFiniteLocallyFree_eq_zero_of_iso_unit C sX
      (SheafOfModules.unit X.ringCatSheaf : X.Modules) (Iso.refl _) hk
    rw [h0]
    simp only [TotalChowClass.zero_apply, TensorProduct.tmul_zero, map_zero]

end HodgeAtoms.SchemeGRR
