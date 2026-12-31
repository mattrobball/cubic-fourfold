module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scheme_grr.operations
public import TauCeti.RingTheory.PowerSeries.MultiplicativeSequence
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.RingTheory.PowerSeries.Inverse

public import StacksFrontier.AlgebraicGeometry.Chow.LocalizedChern.RegularImmersionDeformationChernQ

import StacksFrontier.AlgebraicGeometry.Chow.ChangeBaseScheme.GenuineChernClasses
import StacksFrontier.AlgebraicGeometry.Chow.LocalizedChern.ModificationComparison
public noncomputable section
open Stacks.ProjectiveCompletion

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open Stacks.AlgebraicGeometry.RegularIdealSheaf Stacks.AlgebraicGeometry.ReflexiveModules
open scoped TensorProduct
open Stacks.DerivedTensor.RingedSite (derivedTensorProductFunctor)
open Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)

universe u

namespace HodgeAtoms.SchemeGRR

attribute [local instance 10000] HasDerivedCategory.standard

/-- Pushing the rationalized power sum action on a test cycle along a proper map gives the pushforward of the corresponding perfect Chern character cap. -/
theorem powerSumProjected (C : ChowSituation.{u}) {P T Y : Scheme.{u}}
    (sP : P ⟶ C.S) [LocallyOfFiniteType sP] (sY : Y ⟶ C.S) [LocallyOfFiniteType sY]
    (g : T ⟶ P) [LocallyOfFiniteType g] (v : T ⟶ Y) [IsProper v] (hv : v ≫ sY = g ≫ sP)
    {E : DerivedCategory P.Modules} (hE : HasDefinedChernClasses E)
    (p : ℕ) (k : ℤ) (q : ℚ) (α : chowGroup C (g ≫ sP) k) :
    DirectSum.of (fun j : ℤ => ℚ ⊗[ℤ] chowGroup C sY j) (k - p)
      (((p.factorial : ℚ)⁻¹ * q) ⊗ₜ chowPush C (g ≫ sP) sY v hv (k - p)
        ((perfectPowerSumComponent C sP hE p).idRule C _ (gysinSystemOfInvertible C) g k α)) =
    rationalProperChowPushforward C (g ≫ sP) sY (f := v) hv
      (rationalChowCap C (gysinSystemOfInvertible C) (g ≫ sP) p
        (perfectChernCharacterComponent C (g ≫ sP) (hE.derivedPullback g) p)
        (DirectSum.of (fun j : ℤ => ℚ ⊗[ℤ] chowGroup C (g ≫ sP) j) k (q ⊗ₜ α))) := by
  symm
  refine (congrArg (rationalProperChowPushforward C (g ≫ sP) sY (f := v) hv)
    (rationalChowCap_of_tmul C (gysinSystemOfInvertible C) (g ≫ sP) p
    (p.factorial : ℚ)⁻¹ (perfectPowerSumComponent C (g ≫ sP) (hE.derivedPullback g) p)
    k q α)).trans ?_
  rw [rationalProperChowPushforward_of_tmul]
  have hα := chowGroupCongr_heq C (Category.id_comp (g ≫ sP)).symm k α
  have hβ := chowGroupCongr_heq C (congrArg (· ≫ sP) (Category.id_comp g)).symm k α
  have hr := TotalChowClass.idRule_res_apply_heq g (sY := sP) rfl (perfectPowerSum C sP hE p)
    p (𝟙 T) k _ _ (hα.trans hβ.symm)
  rw [res_perfectPowerSum_derivedPullback C sP hE g rfl (hE.derivedPullback g) p] at hr
  have hs := BivariantClass.idRule_heq_congr (perfectPowerSumComponent C sP hE p)
    (Category.id_comp g) k _ _ hβ
  have ht := eq_of_heq ((chowCohomologyCap_heq_idRule C (g ≫ sP)
    (perfectPowerSumComponent C (g ≫ sP) (hE.derivedPullback g) p) k α).trans (hr.trans hs))
  rw [ht]

end HodgeAtoms.SchemeGRR
