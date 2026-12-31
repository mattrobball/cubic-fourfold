module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scheme_grr.operations
public import TauCeti.RingTheory.PowerSeries.MultiplicativeSequence
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.RingTheory.PowerSeries.Inverse

public import StacksFrontier.AlgebraicGeometry.Chow.LocalizedChern.RegularImmersionDeformationChernQ


public import StacksFrontier.AlgebraicGeometry.Chow.SplittingPrinciple.ExteriorPowerChernClasses
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassArbitraryRank.BivariantChernCharacter

import HodgeAtoms.Nodes.«def».scheme_grr.immersion_along.resolution_sum
import HodgeAtoms.Nodes.«def».scheme_grr.immersion_along.root_power
import HodgeAtoms.Nodes.«def».scheme_grr.immersion_along.tensor_subset

public noncomputable section
open Stacks.ProjectiveCompletion

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open Stacks.AlgebraicGeometry.RegularIdealSheaf Stacks.AlgebraicGeometry.ReflexiveModules
open scoped TensorProduct

universe u

namespace HodgeAtoms.SchemeGRR

attribute [local instance 10000] HasDerivedCategory.standard

/-- After restriction to simultaneous Chern roots of all exterior powers, the rationalized power sum of an exterior resolution is the alternating sum of powers of subset sums divided by the factorial. -/
theorem exteriorCharacterRoots (C : ChowSituation.{u}) {P T : Scheme.{u}}
    (sP : P ⟶ C.S) [LocallyOfFiniteType sP] (g : T ⟶ P) [LocallyOfFiniteType g]
    (M : P.Modules) (r : ℕ)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} M r]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u,u,u} M]
    {F : DerivedCategory P.Modules} (R : ExteriorPowerResolution F M) (hF : HasDefinedChernClasses F)
    {U : Scheme.{u}} (sU : U ⟶ C.S) [LocallyOfFiniteType sU] (h : U ⟶ T) [LocallyOfFiniteType h]
    (hs : h ≫ g ≫ sP = sU) (t : Fin r → chernBicommutant C sU)
    (ht : ∀ i, (t i : TotalChowClass C sU).IsHomogeneous 1)
    (p : ℕ) :
    letI := pullbackPreservesRank_of_isFiniteLocallyFreeOfRank M r g
    let D := (Scheme.Modules.pullback h).obj ((Scheme.Modules.pullback g).obj M)
    letI := pullbackPreservesRank_of_isFiniteLocallyFreeOfRank ((Scheme.Modules.pullback g).obj M) r h
    ∀ (_ : ∀ n : ℕ, @totalChern C U sU _ (Stacks.AlgebraicGeometry.Scheme.Modules.exteriorPower D (n : ℤ))
        (r.choose n) (Stacks.AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFreeOfRank_exteriorPower D r n) =
      ((∏ I ∈ (Finset.univ : Finset (Fin r)).powersetCard n, (1 + ∑ i ∈ I, t i) :
        chernBicommutant C sU) : TotalChowClass C sU)),
    let A := ℚ ⊗[ℤ] chernBicommutant C sU
    let x : Fin r → A := fun j => -((1 : ℚ) ⊗ₜ[ℤ] t j)
    let ρ := (TotalChowClass.res (C := C) h hs).toAddMonoidHom.toIntLinearMap.lTensor ℚ
    let ι := (chernBicommutant C sU).subtype.toAddMonoidHom.toIntLinearMap.lTensor ℚ
    ρ ((p.factorial : ℚ)⁻¹ ⊗ₜ[ℤ] perfectPowerSum C (g ≫ sP) (hF.derivedPullback g) p) =
      ι (algebraMap ℚ A ((p.factorial : ℚ)⁻¹) *
        ∑ I ∈ (Finset.univ : Finset (Fin r)).powerset, (-1 : A) ^ I.card * (∑ j ∈ I, -x j) ^ p) := by
  let := pullbackPreservesRank_of_isFiniteLocallyFreeOfRank M r g
  let D := (Scheme.Modules.pullback h).obj ((Scheme.Modules.pullback g).obj M)
  let := pullbackPreservesRank_of_isFiniteLocallyFreeOfRank ((Scheme.Modules.pullback g).obj M) r h
  intro D₁ hr
  refine Eq.trans ?_ (powersetCharacterTensor C sU t p (p.factorial : ℚ)⁻¹)
  refine congrArg (fun z : TotalChowClass C sU => (p.factorial : ℚ)⁻¹ ⊗ₜ[ℤ] z) ?_
  refine (exteriorResolutionPowerSum C sP g M r R hF sU h hs p).trans ?_
  refine Finset.sum_congr rfl fun n _ => ?_
  have := Stacks.AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFreeOfRank_exteriorPower D r n
  exact congrArg (fun z : TotalChowClass C sU => ((-1 : ℤ) ^ n) • z)
    (powerSumOfChowRoots C sU (Stacks.AlgebraicGeometry.Scheme.Modules.exteriorPower D (n : ℤ))
      (r.choose n) ((Finset.univ : Finset (Fin r)).powersetCard n)
      (by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin])
      (fun I => ∑ j ∈ I, t j) (fun I => isHomogeneous_coe_sum I t ht) (hr n) p)

end HodgeAtoms.SchemeGRR
