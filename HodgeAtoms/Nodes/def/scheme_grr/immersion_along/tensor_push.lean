module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scheme_grr.operations
public import TauCeti.RingTheory.PowerSeries.MultiplicativeSequence
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.RingTheory.PowerSeries.Inverse

public import StacksFrontier.AlgebraicGeometry.Chow.LocalizedChern.RegularImmersionDeformationChernQ

import HodgeAtoms.Nodes.«def».scheme_grr.projection_tensor_cap
import HodgeAtoms.Nodes.«def».scheme_grr.projection_push_cap
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.PerfectPowerSumChernCharacter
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

/-- Under proper pushforward the character cap of a complex tensored with a pulled back vector bundle is a convolution with the character caps of the bundle on the target. -/
theorem tensorPushConvolution (C : ChowSituation.{u}) {T Y : Scheme.{u}}
    (sT : T ⟶ C.S) [LocallyOfFiniteType sT] (sY : Y ⟶ C.S) [LocallyOfFiniteType sY]
    (v : T ⟶ Y) [IsProper v] (hv : v ≫ sY = sT) (G : Y.Modules)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u,u,u} G]
    (hG : HasDefinedChernClasses ((DerivedCategory.singleFunctor Y.Modules 0).obj G))
    {K L : DerivedCategory T.Modules} (hK : HasDefinedChernClasses K) (hL : HasDefinedChernClasses L)
    (e : K ≅ (((derivedTensorProductFunctor T.sheaf).obj
      ((derivedPullback v.toLRSHom.toShHom).obj ((DerivedCategory.singleFunctor Y.Modules 0).obj G))).obj L))
    (p : ℕ) (ξ : DirectSum ℤ fun j : ℤ => ℚ ⊗[ℤ] chowGroup C sT j) :
    rationalProperChowPushforward C sT sY (f := v) hv
      (rationalChowCap C (gysinSystemOfInvertible C) sT p
        (perfectChernCharacterComponent C sT hK p) ξ) =
    ∑ q ∈ Finset.HasAntidiagonal.antidiagonal p,
      rationalChowCap C (gysinSystemOfInvertible C) sY q.1
        (chernCharacterOfFiniteLocallyFree C sY G q.1)
        (rationalProperChowPushforward C sT sY (f := v) hv
          (rationalChowCap C (gysinSystemOfInvertible C) sT q.2
            (perfectChernCharacterComponent C sT hL q.2) ξ)) := by
  subst sT
  have he : perfectChernCharacterComponent C (v ≫ sY) hK p =
      perfectChernCharacterComponent C (v ≫ sY)
        (hasDefinedChernClasses_derivedTensor (hG.derivedPullback v) hL) p := by
    unfold perfectChernCharacterComponent perfectPowerSumComponent
    rw [perfectPowerSum_eq_of_iso C (v ≫ sY) hK
      (hasDefinedChernClasses_derivedTensor (hG.derivedPullback v) hL) e p]
  have hc (i : ℕ) : perfectChernCharacterComponent C sY hG i =
      chernCharacterOfFiniteLocallyFree C sY G i := by
    unfold perfectChernCharacterComponent perfectPowerSumComponent
    rw [perfectPowerSum_eq_powerSumOfFiniteLocallyFree C sY hG G (Iso.refl _) i]
    rfl
  rw [he, projectionTensorCap C (v ≫ sY) (hG.derivedPullback v) hL p, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Module.End.mul_apply, ← hc]
  exact projectionPushCap C sY v _ hG q.1 _

end HodgeAtoms.SchemeGRR
