module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scheme_grr.operations
public import TauCeti.RingTheory.PowerSeries.MultiplicativeSequence
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.RingTheory.PowerSeries.Inverse

public import StacksFrontier.AlgebraicGeometry.Chow.LocalizedChern.RegularImmersionDeformationChernQ


public import StacksFrontier.AlgebraicGeometry.Chow.SplittingPrinciple.ExteriorPowerChernClasses
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassArbitraryRank.BivariantChernCharacter


public noncomputable section
open Stacks.ProjectiveCompletion

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open Stacks.AlgebraicGeometry.RegularIdealSheaf Stacks.AlgebraicGeometry.ReflexiveModules
open scoped TensorProduct

universe u

namespace HodgeAtoms.SchemeGRR

attribute [local instance 10000] HasDerivedCategory.standard

/-- The signed homogeneous Chern components on a splitting scheme are the elementary symmetric polynomials in the negatives of the roots, after rationalization. -/
theorem dualChernElementary (C : ChowSituation.{u}) {T : Scheme.{u}} (sT : T ⟶ C.S)
    [LocallyOfFiniteType sT] (M : T.Modules) (r : ℕ)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} M r]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u,u,u} M]
    {U : Scheme.{u}} (sU : U ⟶ C.S) [LocallyOfFiniteType sU] (h : U ⟶ T) [LocallyOfFiniteType h]
    (hs : h ≫ sT = sU) (t : Fin r → chernBicommutant C sU)
    (ht : ∀ i, (t i : TotalChowClass C sU).IsHomogeneous 1)
    (i : ℕ) :
    letI := pullbackPreservesRank_of_isFiniteLocallyFreeOfRank M r h
    ∀ (_ : totalChern C sU ((Scheme.Modules.pullback h).obj M) r =
      ((∏ i, (1 + t i) : chernBicommutant C sU) : TotalChowClass C sU)),
    let A := ℚ ⊗[ℤ] chernBicommutant C sU
    let x : Fin r → A := fun j => -((1 : ℚ) ⊗ₜ[ℤ] t j)
    let ρ := (TotalChowClass.res (C := C) h hs).toAddMonoidHom.toIntLinearMap.lTensor ℚ
    let ι := (chernBicommutant C sU).subtype.toAddMonoidHom.toIntLinearMap.lTensor ℚ
    ρ ((1 : ℚ) ⊗ₜ[ℤ] (((-1 : ℤ) ^ i) • TotalChowClass.homComponent i (totalChern C sT M r))) =
      ι ((Multiset.map x Finset.univ.val).esymm i) := by
  let := pullbackPreservesRank_of_isFiniteLocallyFreeOfRank M r h
  intro hc
  let A := ℚ ⊗[ℤ] chernBicommutant C sU
  let j : chernBicommutant C sU →ₐ[ℤ] A := Algebra.TensorProduct.includeRight
  let S := ∑ I ∈ (Finset.univ : Finset (Fin r)).powersetCard i, ∏ k ∈ I, t k
  have he : j (((-1 : ℤ)^i) • S) =
      (Multiset.map (fun k => -j (t k)) Finset.univ.val).esymm i := by
    unfold S
    rw [map_zsmul, map_sum, Finset.smul_sum, Finset.esymm_map_val]
    refine Finset.sum_congr rfl fun I hI => ?_
    rw [map_prod, Finset.prod_neg (s := I) (fun k => j (t k)), (Finset.mem_powersetCard.mp hI).2, zsmul_eq_mul]
    simp only [Int.cast_pow, Int.cast_neg, Int.cast_one]
  let ι := (chernBicommutant C sU).subtype.toAddMonoidHom.toIntLinearMap.lTensor ℚ
  refine Eq.trans ?_ (congrArg ι he)
  change (TotalChowClass.res (C := C) h hs).toAddMonoidHom.toIntLinearMap.lTensor ℚ
    ((1 : ℚ) ⊗ₜ[ℤ] (((-1 : ℤ)^i) • TotalChowClass.homComponent i (totalChern C sT M r))) =
    ι ((1 : ℚ) ⊗ₜ[ℤ] (((-1 : ℤ)^i) • S))
  rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, map_zsmul, map_zsmul]
  change (1 : ℚ) ⊗ₜ[ℤ] (((-1 : ℤ)^i) • TotalChowClass.res (C := C) h hs
    (TotalChowClass.homComponent i (totalChern C sT M r))) = _
  rw [TotalChowClass.res_homComponent, TotalChowClass.res_totalChern, hc,
    homPart_coe_prod_one_add Finset.univ t ht]
  <;> rfl

end HodgeAtoms.SchemeGRR
