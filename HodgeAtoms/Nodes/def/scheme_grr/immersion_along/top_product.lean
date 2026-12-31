module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scheme_grr.operations
public import TauCeti.RingTheory.PowerSeries.MultiplicativeSequence
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.RingTheory.PowerSeries.Inverse

public import StacksFrontier.AlgebraicGeometry.Chow.LocalizedChern.RegularImmersionDeformationChernQ

import HodgeAtoms.Nodes.«def».scheme_grr.operations.api
import StacksFrontier.AlgebraicGeometry.Chow.RationalIntersection.ChernCharacterMultiplicative
import StacksFrontier.AlgebraicGeometry.WeilDeRham.FieldBaseChangeChow
public noncomputable section
open Stacks.ProjectiveCompletion

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open Stacks.AlgebraicGeometry.RegularIdealSheaf Stacks.AlgebraicGeometry.ReflexiveModules
open scoped TensorProduct

universe u

namespace HodgeAtoms.SchemeGRR

attribute [local instance 10000] HasDerivedCategory.standard

/-- The degree p cap of any rational total class times the signed homogeneous top Chern class of a rank r bundle is the degree p minus r cap on the signed integral top cap when r is at most p. -/
theorem topCapProduct (C : ChowSituation.{u}) {T : Scheme.{u}} (sT : T ⟶ C.S)
    [LocallyOfFiniteType sT] (M : T.Modules) (r : ℕ)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} M r]
    (p : ℕ) (h : r ≤ p) (c : rationalTotalChowClass C sT)
    (k : ℤ) (a : ℚ) (γ : chowGroup C sT k) :
    totalCap C sT p (c * ((1 : ℚ) ⊗ₜ[ℤ] (((-1 : ℤ) ^ r) •
      TotalChowClass.homComponent r (totalChern C sT M r))))
      (DirectSum.of (fun j : ℤ => ℚ ⊗[ℤ] chowGroup C sT j) k (a ⊗ₜ γ)) =
    totalCap C sT (p - r) c
      (DirectSum.of (fun j : ℤ => ℚ ⊗[ℤ] chowGroup C sT j) (k - r)
        (a ⊗ₜ (((-1 : ℤ) ^ r) • GenuineChern.chernCap C r sT M k (Fin.last r) γ))) := by
  let D := ((-1 : ℤ) ^ r) • TotalChowClass.homComponent r (totalChern C sT M r)
  have hD (i : ℕ) : D i = ((-1 : ℤ) ^ r) •
      (if i = r then totalChern C sT M r i else 0) := by
    have hsm := map_zsmul (TotalChowClass.componentAddHom C sT i)
      ((-1 : ℤ)^r) (TotalChowClass.homComponent r (totalChern C sT M r))
    exact hsm.trans (by rw [← TotalChowClass.homComponent_apply]; rfl)
  have ht : chowCohomologyCap C (gysinSystemOfInvertible C) sT r (D r) k γ =
      ((-1 : ℤ) ^ r) • GenuineChern.chernCap C r sT M k (Fin.last r) γ := by
    rw [hD, ite_eq_left rfl]
    let f := AddMonoidHom.mk' (fun b => chowCohomologyCap C (gysinSystemOfInvertible C) sT r b k γ)
      (fun b c => chowCohomologyCap_add_apply C _ sT r b c k γ)
    refine (map_zsmul f ((-1 : ℤ)^r) (totalChern C sT M r r)).trans ?_
    exact congrArg (fun z => ((-1 : ℤ)^r) • z)
      (eq_of_heq (Stacks.WeilDeRham.chowCohomologyCap_totalChern_heq C sT M r (Fin.last r) k γ))
  induction c using TensorProduct.induction_on with
  | zero => simp only [zero_mul, totalCap_eq, map_zero, LinearMap.zero_apply]
  | add x y hx hy => rw [add_mul, totalCap_add, totalCap_add, LinearMap.add_apply,
      LinearMap.add_apply, hx, hy]
  | tmul b E =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, totalCap_tmul, totalCap_tmul]
    refine (congrArg (fun f => f (DirectSum.of (fun j : ℤ => ℚ ⊗[ℤ] chowGroup C sT j)
      k (a ⊗ₜ γ))) (rationalChowCap_tmul_mul_apply C sT E D b 1 p)).trans ?_
    rw [Finset.sum_eq_single_of_mem r (Finset.mem_range.mpr (by omega))]
    · rw [Module.End.mul_apply, rationalChowCap_of_tmul, ht, one_mul]
      rfl
    · intro j _ hj
      rw [hD, ite_eq_right hj, smul_zero, TensorProduct.tmul_zero, map_zero, mul_zero]

end HodgeAtoms.SchemeGRR
