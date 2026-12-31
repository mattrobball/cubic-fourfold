module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scheme_grr.operations
public import TauCeti.RingTheory.PowerSeries.MultiplicativeSequence
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.RingTheory.PowerSeries.Inverse

public import StacksFrontier.AlgebraicGeometry.Chow.LocalizedChern.RegularImmersionDeformationChernQ


public import StacksFrontier.AlgebraicGeometry.Chow.SplittingPrinciple.ExteriorPowerChernClasses
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassArbitraryRank.BivariantChernCharacter

import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.PerfectPowerSumChernCharacter
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.PowerSumComplex
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.PowerSumSeries
import StacksFrontier.AlgebraicGeometry.DeRham.ExteriorPowerPullback
public noncomputable section
open Stacks.ProjectiveCompletion

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open Stacks.AlgebraicGeometry.RegularIdealSheaf Stacks.AlgebraicGeometry.ReflexiveModules
open scoped TensorProduct

universe u

namespace HodgeAtoms.SchemeGRR

attribute [local instance 10000] HasDerivedCategory.standard

/-- The integral power sum of a twice restricted exterior resolution is the alternating sum of the power sums of the exterior powers of the twice pulled back bundle. -/
theorem exteriorResolutionPowerSum (C : ChowSituation.{u}) {P T : Scheme.{u}}
    (sP : P ⟶ C.S) [LocallyOfFiniteType sP] (g : T ⟶ P) [LocallyOfFiniteType g]
    (M : P.Modules) (r : ℕ)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} M r]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u,u,u} M]
    {F : DerivedCategory P.Modules} (R : ExteriorPowerResolution F M) (hF : HasDefinedChernClasses F)
    {U : Scheme.{u}} (sU : U ⟶ C.S) [LocallyOfFiniteType sU] (h : U ⟶ T) [LocallyOfFiniteType h]
    (hs : h ≫ g ≫ sP = sU)
    (p : ℕ) :
    letI := pullbackPreservesRank_of_isFiniteLocallyFreeOfRank M r g
    let D := (Scheme.Modules.pullback h).obj ((Scheme.Modules.pullback g).obj M)
    letI := pullbackPreservesRank_of_isFiniteLocallyFreeOfRank ((Scheme.Modules.pullback g).obj M) r h
    TotalChowClass.res (C := C) h hs (perfectPowerSum C (g ≫ sP) (hF.derivedPullback g) p) =
      ∑ n ∈ Finset.range (r + 1), ((-1 : ℤ) ^ n) •
        @powerSumTotal C U sU _ (Stacks.AlgebraicGeometry.Scheme.Modules.exteriorPower D (n : ℤ))
          (r.choose n) (Stacks.AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFreeOfRank_exteriorPower D r n) p := by
  rw [← res_perfectPowerSum_derivedPullback C sP hF g rfl (hF.derivedPullback g) p,
    perfectPowerSum_eq_powerSumComplex C sP hF (R.isLocallyBoundedFiniteLocallyFree r)
      R.iso.some.symm p,
    powerSumComplex_eq_sum_Icc C sP (R.isLocallyBoundedFiniteLocallyFree r) (-(r : ℤ)) 0
      (fun m hm ↦ hm.elim (fun h ↦ R.isZero_X_of_lt r m h) (fun h ↦ R.isZero_of_pos m h)) p]
  have hIcc : Finset.Icc (-(r : ℤ)) 0 =
      (Finset.range (r + 1)).image (fun n : ℕ ↦ -(n : ℤ)) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hm
      exact ⟨(-m).toNat, by omega, by omega⟩
    · rintro ⟨n, hn, rfl⟩
      omega
  rw [hIcc, Finset.sum_image (fun a _ b _ hab ↦ by omega)]
  simp only [map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have := R.isFiniteLocallyFreeOfRank_X r (-(n : ℤ))
  have := Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree
    (R.complex.X (-(n : ℤ))) (Stacks.Chow.exteriorPowerRanks r (-(n : ℤ)))
  have := Stacks.AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFreeOfRank_exteriorPower M r n
  have := Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree
    (Stacks.AlgebraicGeometry.Scheme.Modules.exteriorPower M (n : ℤ)) (r.choose n)
  have := pullbackPreservesRank_of_isFiniteLocallyFreeOfRank M r g
  have := pullbackPreservesRank_of_isFiniteLocallyFreeOfRank
    ((Scheme.Modules.pullback g).obj M) r h
  have := Stacks.AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFreeOfRank_exteriorPower
    ((Scheme.Modules.pullback g).obj M) r n
  have := Stacks.AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFreeOfRank_exteriorPower
    ((Scheme.Modules.pullback h).obj ((Scheme.Modules.pullback g).obj M)) r n
  have := pullbackPreservesRank_of_isFiniteLocallyFreeOfRank
    (Stacks.AlgebraicGeometry.Scheme.Modules.exteriorPower M (n : ℤ)) (r.choose n) g
  have := pullbackPreservesRank_of_isFiniteLocallyFreeOfRank
    (Stacks.AlgebraicGeometry.Scheme.Modules.exteriorPower
      ((Scheme.Modules.pullback g).obj M) (n : ℤ)) (r.choose n) h
  rw [Int.negOnePow_neg, Int.coe_negOnePow_natCast,
    powerSumOfFiniteLocallyFree_congr C sP _ (R.termIso n) p,
    powerSumOfFiniteLocallyFree_eq_powerSumTotal C sP _ (r.choose n) p,
    res_powerSumTotal C sP g rfl _ (r.choose n) p,
    powerSumTotal_eq_of_iso (r := r.choose n) (r' := r.choose n) C (g ≫ sP)
      (Stacks.AlgebraicGeometry.Scheme.Modules.exteriorPowerPullbackIso g M (n : ℤ)) p,
    res_powerSumTotal C (g ≫ sP) h hs _ (r.choose n) p,
    powerSumTotal_eq_of_iso (r := r.choose n) (r' := r.choose n) C sU
      (Stacks.AlgebraicGeometry.Scheme.Modules.exteriorPowerPullbackIso h
        ((Scheme.Modules.pullback g).obj M) (n : ℤ)) p]

end HodgeAtoms.SchemeGRR
