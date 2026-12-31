module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scheme_grr.operations
public import TauCeti.RingTheory.PowerSeries.MultiplicativeSequence
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.RingTheory.PowerSeries.Inverse

public import StacksFrontier.AlgebraicGeometry.Chow.LocalizedChern.RegularImmersionDeformationChernQ

import HodgeAtoms.Nodes.«def».scheme_grr.operations.api
import HodgeAtoms.Nodes.«def».scheme_grr.immersion_along.koszul_identity
import HodgeAtoms.Nodes.«def».scheme_grr.immersion_along.top_product

public noncomputable section
open Stacks.ProjectiveCompletion

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open Stacks.AlgebraicGeometry.RegularIdealSheaf Stacks.AlgebraicGeometry.ReflexiveModules
open scoped TensorProduct

universe u

namespace HodgeAtoms.SchemeGRR

attribute [local instance 10000] HasDerivedCategory.standard

/-- For a complex resolved by the exterior powers of a rank r bundle, the degree p character cap on a test vanishes below r and otherwise equals the inverse Todd component of the dual applied to the signed top Chern cap. -/
theorem koszulCharacterCap (C : ChowSituation.{u}) {P T : Scheme.{u}}
    (sP : P ⟶ C.S) [LocallyOfFiniteType sP] (g : T ⟶ P) [LocallyOfFiniteType g]
    (M : P.Modules) (r : ℕ)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} M r]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u,u,u} M]
    {F : DerivedCategory P.Modules} (R : ExteriorPowerResolution F M) (hF : HasDefinedChernClasses F)
    (p : ℕ) (k : ℤ) (a : ℚ) (γ : chowGroup C (g ≫ sP) k) :
    letI := pullbackPreservesRank_of_isFiniteLocallyFreeOfRank M r g
    letI := Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree.{u,u,u}
      ((Scheme.Modules.pullback g).obj M) r
    rationalChowCap C (gysinSystemOfInvertible C) (g ≫ sP) p
      (perfectChernCharacterComponent C (g ≫ sP) (hF.derivedPullback g) p)
      (DirectSum.of (fun j : ℤ => ℚ ⊗[ℤ] chowGroup C (g ≫ sP) j) k (a ⊗ₜ γ)) =
    if r ≤ p then
      totalCap C (g ≫ sP) (p - r)
        (chernEval C (g ≫ sP) (dualSheaf ((Scheme.Modules.pullback g).obj M))
          ((bernoulli'PowerSeries ℚ)⁻¹.multiplicativeSequence r (p - r)))
        (DirectSum.of (fun j : ℤ => ℚ ⊗[ℤ] chowGroup C (g ≫ sP) j) (k - r)
          (a ⊗ₜ (((-1 : ℤ) ^ r) • GenuineChern.chernCap C r (g ≫ sP)
            ((Scheme.Modules.pullback g).obj M) k (Fin.last r) γ)))
    else 0 := by
  let := pullbackPreservesRank_of_isFiniteLocallyFreeOfRank M r g
  let := Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree.{u,u,u}
    ((Scheme.Modules.pullback g).obj M) r
  have eqn := koszulCharacterIdentity C sP g M r R hF p
  let ξ := DirectSum.of (fun j : ℤ => ℚ ⊗[ℤ] chowGroup C (g ≫ sP) j) k (a ⊗ₜ γ)
  have he := congrArg (fun c => totalCap C (g ≫ sP) p c ξ) eqn
  rw [totalCap_tmul] at he
  refine he.trans ?_
  by_cases h : r ≤ p
  · simp only [ite_eq_left h]
    exact topCapProduct C (g ≫ sP) ((Scheme.Modules.pullback g).obj M) r p h _ k a γ
  · simp only [ite_eq_right h, totalCap_eq, map_zero, LinearMap.zero_apply]

end HodgeAtoms.SchemeGRR
