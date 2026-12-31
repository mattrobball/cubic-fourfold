module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scheme_grr.operations
public import TauCeti.RingTheory.PowerSeries.MultiplicativeSequence
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.RingTheory.PowerSeries.Inverse

public import StacksFrontier.AlgebraicGeometry.Chow.LocalizedChern.RegularImmersionDeformationChernQ


public import StacksFrontier.AlgebraicGeometry.Chow.SplittingPrinciple.ExteriorPowerChernClasses
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassArbitraryRank.BivariantChernCharacter

import HodgeAtoms.Nodes.«def».scheme_grr.immersion_along.elementary
import HodgeAtoms.Nodes.«def».scheme_grr.immersion_along.eval_roots
import StacksFrontier.AlgebraicGeometry.Chow.SplittingPrinciple.DualTotalChern

public noncomputable section
open Stacks.ProjectiveCompletion

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open Stacks.AlgebraicGeometry.RegularIdealSheaf Stacks.AlgebraicGeometry.ReflexiveModules
open scoped TensorProduct

universe u

namespace HodgeAtoms.SchemeGRR

attribute [local instance 10000] HasDerivedCategory.standard

/-- For a split pullback the product of a Chern polynomial of the dual bundle and the signed top class restricts to the product of the negated roots times the polynomial evaluated on their elementary symmetric functions. -/
theorem dualToddRoots (C : ChowSituation.{u}) {T : Scheme.{u}} (sT : T ⟶ C.S)
    [LocallyOfFiniteType sT] (M : T.Modules) (r : ℕ)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} M r]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u,u,u} M]
    {U : Scheme.{u}} (sU : U ⟶ C.S) [LocallyOfFiniteType sU] (h : U ⟶ T) [LocallyOfFiniteType h]
    (hs : h ≫ sT = sU) (t : Fin r → chernBicommutant C sU)
    (ht : ∀ i, (t i : TotalChowClass C sU).IsHomogeneous 1)
    (P : MvPolynomial (Fin r) ℚ) :
    letI := pullbackPreservesRank_of_isFiniteLocallyFreeOfRank M r h
    ∀ (_ : totalChern C sU ((Scheme.Modules.pullback h).obj M) r =
      ((∏ i, (1 + t i) : chernBicommutant C sU) : TotalChowClass C sU)),
    let A := ℚ ⊗[ℤ] chernBicommutant C sU
    let x : Fin r → A := fun j => -((1 : ℚ) ⊗ₜ[ℤ] t j)
    let ρ := (TotalChowClass.res (C := C) h hs).toAddMonoidHom.toIntLinearMap.lTensor ℚ
    let ι := (chernBicommutant C sU).subtype.toAddMonoidHom.toIntLinearMap.lTensor ℚ
    ρ (chernEval C sT (dualSheaf M) P *
      ((1 : ℚ) ⊗ₜ[ℤ] (((-1 : ℤ) ^ r) • TotalChowClass.homComponent r (totalChern C sT M r)))) =
    ι ((∏ j, x j) * MvPolynomial.aeval
      (fun j : Fin r => (Multiset.map x Finset.univ.val).esymm (j.val + 1)) P) := by
  let := pullbackPreservesRank_of_isFiniteLocallyFreeOfRank M r h
  intro hc
  let A := ℚ ⊗[ℤ] chernBicommutant C sU
  let x : Fin r → A := fun j => -((1 : ℚ) ⊗ₜ[ℤ] t j)
  let y : Fin r → A := fun j => (Multiset.map x Finset.univ.val).esymm (j.val + 1)
  let ρ : rationalTotalChowClass C sT →ₐ[ℚ] rationalTotalChowClass C sU :=
    Algebra.TensorProduct.map (AlgHom.id ℚ ℚ) (TotalChowClass.res (C := C) h hs).toIntAlgHom
  let ι : A →ₐ[ℚ] rationalTotalChowClass C sU :=
    Algebra.TensorProduct.map (AlgHom.id ℚ ℚ) (chernBicommutant C sU).subtype.toIntAlgHom
  have he (i : ℕ) : ρ ((1 : ℚ) ⊗ₜ[ℤ] (((-1 : ℤ) ^ i) • TotalChowClass.homComponent i
      (totalChern C sT M r))) = ι ((Multiset.map x Finset.univ.val).esymm i) :=
    dualChernElementary C sT M r sU h hs t ht i hc
  have hy (j : Fin r) : ρ ((1 : ℚ) ⊗ₜ[ℤ] TotalChowClass.homComponent (j.val + 1)
      (totalChernClassOfModule C sT (dualSheaf M))) = ι (y j) := by
    rw [totalChernClassOfModule_eq_totalChern C sT (dualSheaf M) r, homPart_totalChern_dualSheaf]
    exact he _
  have htop : (Multiset.map x Finset.univ.val).esymm r = ∏ j, x j := by
    have hps := Finset.powersetCard_self (Finset.univ : Finset (Fin r))
    rw [Finset.card_univ, Fintype.card_fin] at hps
    rw [Finset.esymm_map_val, hps, Finset.sum_singleton]
  change ρ (chernEval C sT (dualSheaf M) P *
    ((1 : ℚ) ⊗ₜ[ℤ] (((-1 : ℤ) ^ r) • TotalChowClass.homComponent r (totalChern C sT M r)))) =
    ι ((∏ j, x j) * MvPolynomial.aeval y P)
  rw [map_mul, chernEvalAtRoots C sT (dualSheaf M) ρ ι y hy P, he r, htop, ← map_mul, mul_comm]

end HodgeAtoms.SchemeGRR
