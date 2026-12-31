module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scheme_grr.operations
public import TauCeti.RingTheory.PowerSeries.MultiplicativeSequence
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.RingTheory.PowerSeries.Inverse

public import StacksFrontier.AlgebraicGeometry.Chow.LocalizedChern.RegularImmersionDeformationChernQ


public import StacksFrontier.AlgebraicGeometry.Chow.SplittingPrinciple.ExteriorPowerChernClasses
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassArbitraryRank.BivariantChernCharacter

import HodgeAtoms.Nodes.«def».scheme_grr.operations.api
public noncomputable section
open Stacks.ProjectiveCompletion

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open Stacks.AlgebraicGeometry.RegularIdealSheaf Stacks.AlgebraicGeometry.ReflexiveModules
open scoped TensorProduct

universe u

namespace HodgeAtoms.SchemeGRR

attribute [local instance 10000] HasDerivedCategory.standard

/-- If the images of the Chern classes coincide with a list of values in a commutative rational algebra, the image of a rational Chern polynomial is its evaluation on that list. -/
theorem chernEvalAtRoots (C : ChowSituation.{u}) {T : Scheme.{u}} (sT : T ⟶ C.S)
    [LocallyOfFiniteType sT] (M : T.Modules)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u,u,u} M]
    {A B : Type (u+1)} [CommRing A] [Algebra ℚ A] [Ring B] [Algebra ℚ B]
    (ρ : rationalTotalChowClass C sT →ₐ[ℚ] B) (ι : A →ₐ[ℚ] B)
    {r : ℕ} (y : Fin r → A)
    (hy : ∀ j : Fin r, ρ ((1 : ℚ) ⊗ₜ[ℤ] TotalChowClass.homComponent (j.val + 1)
      (totalChernClassOfModule C sT M)) = ι (y j))
    (P : MvPolynomial (Fin r) ℚ) :
    ρ (chernEval C sT M P) = ι (MvPolynomial.aeval y P) := by
  let v : Fin r → Option ℕ+ := fun j => some (Nat.succPNat j.val)
  let j : TotalChowClass C sT →+* rationalTotalChowClass C sT :=
    (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ) (B := TotalChowClass C sT)).toRingHom
  let f : MvPolynomial (Fin r) ℤ →+* B := ρ.toRingHom.comp
    (j.comp ((chernPolynomialClass C sT M).comp (MvPolynomial.rename v).toRingHom))
  let g : MvPolynomial (Fin r) ℤ →+* B := ι.toRingHom.comp (MvPolynomial.aeval y).toRingHom
  have hfg : f = g := by
    apply MvPolynomial.ringHom_ext
    · intro z
      rw [show (MvPolynomial.C z : MvPolynomial (Fin r) ℤ) = (z : MvPolynomial (Fin r) ℤ)
        by simp, map_intCast, map_intCast]
    · intro k
      change ρ (j (chernPolynomialClass C sT M (MvPolynomial.rename v (MvPolynomial.X k)))) =
        ι (MvPolynomial.aeval y (MvPolynomial.X k : MvPolynomial (Fin r) ℤ))
      rw [MvPolynomial.rename_X, MvPolynomial.aeval_X]
      unfold v
      rw [chernPolynomialClass_X_some]
      exact hy k
  rw [chernEval_eq, map_sum]
  conv_rhs => rw [P.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have he := DFunLike.congr_fun hfg (MvPolynomial.monomial m 1)
  change ρ (j (chernPolynomialClass C sT M (MvPolynomial.rename v (MvPolynomial.monomial m 1)))) =
    ι (MvPolynomial.aeval y (MvPolynomial.monomial m (1 : ℤ))) at he
  rw [MvPolynomial.rename_monomial, MvPolynomial.aeval_monomial, map_one (algebraMap ℤ A), one_mul] at he
  rw [MvPolynomial.aeval_monomial, map_mul ι, ι.commutes, ← he, ← ρ.commutes, ← map_mul ρ]
  change ρ (_ ⊗ₜ[ℤ] _) = ρ (((P.coeff m) ⊗ₜ[ℤ] (1 : TotalChowClass C sT)) *
    ((1 : ℚ) ⊗ₜ[ℤ] chernPolynomialClass C sT M (MvPolynomial.monomial (m.mapDomain v) 1)))
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

end HodgeAtoms.SchemeGRR
