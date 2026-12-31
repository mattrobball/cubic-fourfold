module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scheme_grr.operations
public import TauCeti.RingTheory.PowerSeries.MultiplicativeSequence
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.RingTheory.PowerSeries.Inverse

public import StacksFrontier.AlgebraicGeometry.Chow.LocalizedChern.RegularImmersionDeformationChernQ


import HodgeAtoms.Nodes.«def».scheme_grr.immersion_along.inv_todd
import HodgeAtoms.Nodes.«def».scheme_grr.immersion_along.koszul_exp
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassArbitraryRank.SecondAdamsChernScaling
import Mathlib.RingTheory.Flat.Basic
import HodgeAtoms.Nodes.«def».scheme_grr.immersion_along.exterior_roots
import HodgeAtoms.Nodes.«def».scheme_grr.immersion_along.dual_roots

public noncomputable section
open Stacks.ProjectiveCompletion

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open Stacks.AlgebraicGeometry.RegularIdealSheaf Stacks.AlgebraicGeometry.ReflexiveModules
open scoped TensorProduct

universe u

namespace HodgeAtoms.SchemeGRR

attribute [local instance 10000] HasDerivedCategory.standard

/-- The rationalized power sum of an exterior power resolution on any test is the inverse Todd component times the signed homogeneous top Chern class in the rational total Chow ring, with vanishing below the rank. -/
theorem koszulCharacterIdentity (C : ChowSituation.{u}) {P T : Scheme.{u}}
    (sP : P ⟶ C.S) [LocallyOfFiniteType sP] (g : T ⟶ P) [LocallyOfFiniteType g]
    (M : P.Modules) (r : ℕ)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} M r]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u,u,u} M]
    {F : DerivedCategory P.Modules} (R : ExteriorPowerResolution F M) (hF : HasDefinedChernClasses F)
    (p : ℕ) :
    letI := pullbackPreservesRank_of_isFiniteLocallyFreeOfRank M r g
    letI := Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree.{u,u,u}
      ((Scheme.Modules.pullback g).obj M) r
    ((p.factorial : ℚ)⁻¹ ⊗ₜ[ℤ] perfectPowerSum C (g ≫ sP) (hF.derivedPullback g) p) =
    if r ≤ p then
      chernEval C (g ≫ sP) (dualSheaf ((Scheme.Modules.pullback g).obj M))
        ((bernoulli'PowerSeries ℚ)⁻¹.multiplicativeSequence r (p - r)) *
      ((1 : ℚ) ⊗ₜ[ℤ] (((-1 : ℤ) ^ r) • TotalChowClass.homComponent r
        (totalChern C (g ≫ sP) ((Scheme.Modules.pullback g).obj M) r)))
    else 0 := by
  let D := (Scheme.Modules.pullback g).obj M
  let := pullbackPreservesRank_of_isFiniteLocallyFreeOfRank M r g
  let := Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree.{u,u,u} D r
  obtain ⟨S, -, -, -, hu, hf, -⟩ := exists_splittingMorphism_isProjective C (g ≫ sP)
    Unit (fun _ => D) (fun _ => r) (fun _ => inferInstance)
  have hinj := TotalChowClass.res_injective_of_universallyChowInjective
    (C := C) S.π S.hsP _ S.relDim hu
  apply Module.Flat.lTensor_preserves_injective_linearMap (M := ℚ)
    (TotalChowClass.res (C := C) S.π S.hsP).toAddMonoidHom.toIntLinearMap hinj
  obtain ⟨t, ht, hr⟩ := exists_chernRoots_exteriorPower C S.sP (hf ())
  let := pullbackPreservesRank_of_isFiniteLocallyFreeOfRank D r S.π
  have hD := totalChern_eq_coe_prod_of_chernRoots C S.sP _ t (hr 1)
  let A := ℚ ⊗[ℤ] chernBicommutant C S.sP
  let x : Fin r → A := fun j => -((1 : ℚ) ⊗ₜ[ℤ] t j)
  let ι := (chernBicommutant C S.sP).subtype.toAddMonoidHom.toIntLinearMap.lTensor ℚ
  refine (exteriorCharacterRoots C sP g M r R hF S.sP S.π S.hsP t ht p hr).trans ?_
  refine (congrArg ι ((koszulExpCoeff A x p).symm.trans (invToddRootProduct A x p))).trans ?_
  by_cases h : r ≤ p
  · simp only [ite_eq_left h]
    exact (dualToddRoots C (g ≫ sP) D r S.sP S.π S.hsP t ht
      ((bernoulli'PowerSeries ℚ)⁻¹.multiplicativeSequence r (p - r)) hD).symm
  · simp only [ite_eq_right h, map_zero]

end HodgeAtoms.SchemeGRR
