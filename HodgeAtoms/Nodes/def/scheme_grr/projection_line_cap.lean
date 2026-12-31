module
import HodgeAtoms.Nodes.«def».scheme_grr.projection_first_chern_power_cap

public meta import HodgeAtoms.Blueprint.Attr

public import StacksFrontier.AlgebraicGeometry.Chow.AdamsOperator.WholeSchemeChernMaps
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassArbitraryRank.InvertibleChernScaling
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.TwistFormula
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.DerivedChernClasses
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.TwistByInvertible
public import StacksFrontier.AlgebraicGeometry.Chow.ChernWhitney.InvertibleSubsheaf
public import StacksFrontier.AlgebraicGeometry.Chow.RationalIntersection.ChernCharacterMultiplicative
public import StacksFrontier.AlgebraicGeometry.Constructions.ProjTwistTensorPow
public import StacksFrontier.AlgebraicGeometry.Duality.ProjectiveSpace.DerivedPushforwardTwist
public import StacksFrontier.AlgebraicGeometry.WeilDeRham.FieldBaseChangeChow
public import Mathlib.RingTheory.PowerSeries.Exp
import TauCeti.RingTheory.PowerSeries.Exp.Basic

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open Stacks.AlgebraicGeometry (projectiveSpaceOver)
open Stacks.AlgebraicGeometry.ProjTwistTensorPow (twistOver)
open PowerSeries
open scoped TensorProduct

universe u

namespace HodgeAtoms.SchemeGRR

attribute [local instance 10000] HasDerivedCategory.standard

/-- The degree-`j` Chern character component of `𝒪(-i)` on projective space, capped at
degree `j`, is the coefficient of `exp(-X)^i` times the `j`-th power of cap product with
`c₁(𝒪(1))`. -/
theorem projectionLineCap (C : ChowSituation.{u}) {T : Scheme.{u}} (sT : T ⟶ C.S)
    [LocallyOfFiniteType sT] (n i j : ℕ)
    (hd : HasDefinedChernClasses (X := projectiveSpaceOver n T)
      (DerivedCategory.Q.obj (singleZero (twistOver n T (-(i : ℤ)))))) :
    let sX := (projectiveSpaceOver n T ↘ T) ≫ sT
    rationalChowCap C (gysinSystemOfInvertible C) sX j
      (perfectChernCharacterComponent C sX hd j) =
    coeff j ((rescale (-1 : ℚ) (exp ℚ)) ^ i) •
      (rationalChowCap C (gysinSystemOfInvertible C) sX 1
        ((1 : ℚ) ⊗ₜ[ℤ] GenuineChern.firstChernClass C sX (twistOver n T 1))) ^ j := by
  show rationalChowCap C (gysinSystemOfInvertible C) ((projectiveSpaceOver n T ↘ T) ≫ sT) j
      (perfectChernCharacterComponent C ((projectiveSpaceOver n T ↘ T) ≫ sT) hd j) =
    coeff j ((rescale (-1 : ℚ) (exp ℚ)) ^ i) •
      (rationalChowCap C (gysinSystemOfInvertible C) ((projectiveSpaceOver n T ↘ T) ≫ sT) 1
        ((1 : ℚ) ⊗ₜ[ℤ] GenuineChern.firstChernClass C
          ((projectiveSpaceOver n T ↘ T) ≫ sT) (twistOver n T 1))) ^ j
  -- The first Chern class of a module isomorphic to the structure sheaf vanishes.
  have hunit : ∀ {Y : Scheme.{u}} (sY : Y ⟶ C.S) [LocallyOfFiniteType sY]
      (M : Y.Modules) [AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} M 1]
      [AlgebraicGeometry.SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property M]
      (e : M ≅ SheafOfModules.unit Y.ringCatSheaf),
      TotalChowClass.firstChernTotal C sY M = 0 := by
    intro Y sY _ M _ _ e
    have h1 : totalChern C sY M 1 = 1 := totalChern_eq_one_of_iso_unit C sY M e
    have h2 : totalChern C sY M 1 =
        1 + TotalChowClass.firstChernTotal C sY M :=
      totalChern_eq_one_add_firstChernTotal C sY M
    have h3 : (1 : TotalChowClass C sY) + TotalChowClass.firstChernTotal C sY M =
        1 + 0 := by
      rw [← h2, h1]
      simp
    exact add_left_cancel_iff.mp h3
  -- The first Chern class depends only on the isomorphism class.
  have hcongr : ∀ {Y : Scheme.{u}} (sY : Y ⟶ C.S) [LocallyOfFiniteType sY]
      {M N : Y.Modules}
      [AlgebraicGeometry.SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property M]
      [AlgebraicGeometry.SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property N]
      (e : M ≅ N),
      TotalChowClass.firstChernTotal C sY M =
        TotalChowClass.firstChernTotal C sY N := by
    intro Y sY _ M N _ _ e
    refine TotalChowClass.ext_op fun g _ => ?_
    funext k p
    refine AddMonoidHom.ext fun α => ?_
    rcases eq_or_ne p 1 with rfl | hp
    · haveI := isInvertible_pullback g M
      haveI := isInvertible_pullback g N
      rw [TotalChowClass.op_firstChernTotal_one, TotalChowClass.op_firstChernTotal_one,
        invCap_capOnChow_congr C (g ≫ sY) _ _ ((Scheme.Modules.pullback g).mapIso e)]
    · rw [(TotalChowClass.isHomogeneous_firstChernTotal C sY M).op g k p hp,
        (TotalChowClass.isHomogeneous_firstChernTotal C sY N).op g k p hp]
  -- `c₁(𝒪(-1)) = -c₁(𝒪(1))`: the two twists tensor to the structure sheaf.
  have hneg1 : TotalChowClass.firstChernTotal C ((projectiveSpaceOver n T ↘ T) ≫ sT)
        (twistOver n T (-1)) =
      -TotalChowClass.firstChernTotal C ((projectiveSpaceOver n T ↘ T) ≫ sT)
        (twistOver n T 1) := by
    have h0 : TotalChowClass.firstChernTotal C ((projectiveSpaceOver n T ↘ T) ≫ sT)
        (AlgebraicGeometry.Scheme.Modules.tensorObj (twistOver n T 1) (twistOver n T (-1))) =
        0 := by
      haveI := isFiniteLocallyFreeOfRank_one_of_isInvertible
        (AlgebraicGeometry.Scheme.Modules.tensorObj (twistOver n T 1) (twistOver n T (-1)))
      exact hunit ((projectiveSpaceOver n T ↘ T) ≫ sT)
        (AlgebraicGeometry.Scheme.Modules.tensorObj (twistOver n T 1) (twistOver n T (-1)))
        (Stacks.AlgebraicGeometry.ProjTwistTensorPow.twistOverNegIsoUnit n T 1)
    rw [TotalChowClass.firstChernTotal_tensorObj] at h0
    exact eq_neg_of_add_eq_zero_right h0
  -- `c₁(𝒪(-i)) = (-i) • c₁(𝒪(1))`, by induction on `i` through `twistOverMulIso`.
  have hscale : ∀ i : ℕ,
      TotalChowClass.firstChernTotal C ((projectiveSpaceOver n T ↘ T) ≫ sT)
          (twistOver n T (-(i : ℤ))) =
        (-(i : ℤ)) • TotalChowClass.firstChernTotal C ((projectiveSpaceOver n T ↘ T) ≫ sT)
          (twistOver n T 1) := by
    intro i
    induction i with
    | zero =>
      simp only [Nat.cast_zero, neg_zero, zero_smul]
      haveI := isFiniteLocallyFreeOfRank_one_of_isInvertible (twistOver n T 0)
      exact hunit _ _ (Stacks.AlgebraicGeometry.ProjTwistTensorPow.twistZeroIsoUnit n T)
    | succ i ih =>
      have e : AlgebraicGeometry.Scheme.Modules.tensorObj (twistOver n T (-(i : ℤ)))
            (twistOver n T (-1)) ≅
          twistOver n T (-(((i + 1 : ℕ)) : ℤ)) :=
        Stacks.AlgebraicGeometry.ProjTwistTensorPow.twistOverMulIso n T (-(i : ℤ)) (-1) ≪≫
          eqToIso (congrArg (twistOver n T) (by push_cast; ring))
      calc TotalChowClass.firstChernTotal C ((projectiveSpaceOver n T ↘ T) ≫ sT)
              (twistOver n T (-(((i + 1 : ℕ)) : ℤ))) =
            TotalChowClass.firstChernTotal C ((projectiveSpaceOver n T ↘ T) ≫ sT)
              (AlgebraicGeometry.Scheme.Modules.tensorObj (twistOver n T (-(i : ℤ)))
                (twistOver n T (-1))) :=
          hcongr _ e.symm
        _ = TotalChowClass.firstChernTotal C ((projectiveSpaceOver n T ↘ T) ≫ sT)
              (twistOver n T (-(i : ℤ))) +
            TotalChowClass.firstChernTotal C ((projectiveSpaceOver n T ↘ T) ≫ sT)
              (twistOver n T (-1)) :=
          TotalChowClass.firstChernTotal_tensorObj _ _ _ _
        _ = (-(i : ℤ)) • TotalChowClass.firstChernTotal C
              ((projectiveSpaceOver n T ↘ T) ≫ sT) (twistOver n T 1) +
            -TotalChowClass.firstChernTotal C ((projectiveSpaceOver n T ↘ T) ≫ sT)
              (twistOver n T 1) := by
          rw [ih, hneg1]
        _ = (-(((i + 1 : ℕ)) : ℤ)) • TotalChowClass.firstChernTotal C
              ((projectiveSpaceOver n T ↘ T) ≫ sT) (twistOver n T 1) := by
          have hx : (-TotalChowClass.firstChernTotal C ((projectiveSpaceOver n T ↘ T) ≫ sT)
                (twistOver n T 1)) =
              (-1 : ℤ) • TotalChowClass.firstChernTotal C
                ((projectiveSpaceOver n T ↘ T) ≫ sT) (twistOver n T 1) := by simp
          rw [hx, ← add_zsmul]
          congr 1
          push_cast
          ring
  -- `(exp (-X))^k = exp (-kX)` as power series.
  have hcoeffSeries : ∀ k : ℕ,
      (rescale (-1 : ℚ) (exp ℚ)) ^ k = rescale (-(k : ℚ)) (exp ℚ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, exp_mul_exp_eq_exp_add]
      congr 1
      push_cast
      ring
  have hcoeff : coeff j ((rescale (-1 : ℚ) (exp ℚ)) ^ i) =
      (-(i : ℚ)) ^ j * (j.factorial : ℚ)⁻¹ := by
    rw [hcoeffSeries i, coeff_rescale, coeff_exp_eq_inv_factorial]
  -- Assembly: power sums of `𝒪(-i)[0]` are `c₁(𝒪(-i))^j = (-i)^j c₁(𝒪(1))^j`.
  haveI := isFiniteLocallyFreeOfRank_one_of_isInvertible (twistOver n T (-(i : ℤ)))
  haveI : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u}
      (twistOver n T (-(i : ℤ))) :=
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree _ 1
  have hd' : HasDefinedChernClasses
      ((DerivedCategory.singleFunctor _ 0).obj (twistOver n T (-(i : ℤ)))) := hd
  have hcomp : perfectChernCharacterComponent C ((projectiveSpaceOver n T ↘ T) ≫ sT) hd j =
      ((j.factorial : ℚ)⁻¹) ⊗ₜ[ℤ]
        ((TotalChowClass.firstChernTotal C ((projectiveSpaceOver n T ↘ T) ≫ sT)
          (twistOver n T (-(i : ℤ)))) ^ j) j := by
    simp only [perfectChernCharacterComponent, perfectPowerSumComponent]
    rw [perfectPowerSum_singleFunctor C ((projectiveSpaceOver n T ↘ T) ≫ sT)
      (twistOver n T (-(i : ℤ))) hd' j, modulePowerSumArbitraryRank_eq_pow]
  have hscalePow : ∀ m : ℕ,
      (TotalChowClass.firstChernTotal C ((projectiveSpaceOver n T ↘ T) ≫ sT)
          (twistOver n T (-(i : ℤ)))) ^ m =
        ((-(i : ℤ)) ^ m) • (TotalChowClass.firstChernTotal C
          ((projectiveSpaceOver n T ↘ T) ≫ sT) (twistOver n T 1) ^ m) := by
    intro m
    rw [hscale i]
    simp only [zsmul_eq_mul, Int.cast_pow]
    exact (Int.cast_commute _ _).mul_pow m
  rw [hcomp, hscalePow j, TotalChowClass.zsmul_apply,
    TensorProduct.tmul_smul, TensorProduct.smul_tmul', zsmul_eq_mul,
    projectionFirstChernPowerCap C _ j _ (twistOver n T 1), hcoeff]
  congr 1
  push_cast
  ring

end HodgeAtoms.SchemeGRR
