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

/-- Grouping the subset sums by cardinality and extending scalars to the rationals commutes with the inclusion of the commutative Chern subring in the total Chow ring. -/
theorem powersetCharacterTensor (C : ChowSituation.{u}) {U : Scheme.{u}} (sU : U ⟶ C.S)
    [LocallyOfFiniteType sU] {r : ℕ} (t : Fin r → chernBicommutant C sU) (p : ℕ) (a : ℚ) :
    let A := ℚ ⊗[ℤ] chernBicommutant C sU
    let x : Fin r → A := fun j => -((1 : ℚ) ⊗ₜ[ℤ] t j)
    let ι := (chernBicommutant C sU).subtype.toAddMonoidHom.toIntLinearMap.lTensor ℚ
    a ⊗ₜ[ℤ] (∑ n ∈ Finset.range (r + 1), ((-1 : ℤ) ^ n) •
      ((∑ I ∈ (Finset.univ : Finset (Fin r)).powersetCard n, (∑ j ∈ I, t j) ^ p :
        chernBicommutant C sU) : TotalChowClass C sU)) =
      ι (algebraMap ℚ A a *
        ∑ I ∈ (Finset.univ : Finset (Fin r)).powerset, (-1 : A) ^ I.card * (∑ j ∈ I, -x j) ^ p) := by
  let A := ℚ ⊗[ℤ] chernBicommutant C sU
  let j : chernBicommutant C sU →ₐ[ℤ] A := Algebra.TensorProduct.includeRight
  let S := ∑ n ∈ Finset.range (r + 1), ((-1 : ℤ)^n) •
    ∑ I ∈ (Finset.univ : Finset (Fin r)).powersetCard n, (∑ i ∈ I, t i) ^ p
  have h : j S = ∑ I ∈ (Finset.univ : Finset (Fin r)).powerset,
      (-1 : A) ^ I.card * (∑ i ∈ I, -(-j (t i))) ^ p := by
    rw [Finset.sum_powerset, Finset.card_univ, Fintype.card_fin]
    unfold S
    rw [map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_zsmul, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun I hI => ?_
    rw [(Finset.mem_powersetCard.mp hI).2, map_pow, map_sum, zsmul_eq_mul]
    simp only [Int.cast_pow, Int.cast_neg, Int.cast_one, neg_neg]
  let ι := (chernBicommutant C sU).subtype.toAddMonoidHom.toIntLinearMap.lTensor ℚ
  refine Eq.trans ?_ (congrArg (fun z => ι (algebraMap ℚ A a * z)) h)
  change _ = ι ((a ⊗ₜ[ℤ] (1 : chernBicommutant C sU)) * ((1 : ℚ) ⊗ₜ[ℤ] S))
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, LinearMap.lTensor_tmul]
  unfold S
  rw [map_sum]
  simp only [map_zsmul]
  rfl

end HodgeAtoms.SchemeGRR
