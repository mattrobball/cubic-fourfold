module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scheme_grr.operations
public import TauCeti.RingTheory.PowerSeries.MultiplicativeSequence
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.RingTheory.PowerSeries.Inverse

public import StacksFrontier.AlgebraicGeometry.Chow.LocalizedChern.RegularImmersionDeformationChernQ

public import StacksFrontier.AlgebraicGeometry.Chow.ChangeBaseScheme.ChernCharacterCap

import HodgeAtoms.Nodes.«def».scheme_grr.todd_newton.commute.chernPolynomial_commute
public noncomputable section
open Stacks.ProjectiveCompletion

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open Stacks.AlgebraicGeometry.RegularIdealSheaf Stacks.AlgebraicGeometry.ReflexiveModules
open scoped TensorProduct

universe u

namespace HodgeAtoms.SchemeGRR

attribute [local instance 10000] HasDerivedCategory.standard

/-- If the positive Chern variables of two bundles have identical caps on a fixed cycle, then so do all integral polynomials in those variables. -/
theorem chernPolynomialCapCongr (C : ChowSituation.{u}) {T : Scheme.{u}} (sT : T ⟶ C.S)
    [LocallyOfFiniteType sT] (F G : T.Modules)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u,u,u} F]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u,u,u} G]
    (r : ℕ) (d : ℤ) (β : chowGroup C sT d)
    (h : ∀ (j : Fin r) (m : ℕ),
        (chernPolynomialClass C sT F (MvPolynomial.X (some (Nat.succPNat j.val)))).capFamily d m β =
      (chernPolynomialClass C sT G (MvPolynomial.X (some (Nat.succPNat j.val)))).capFamily d m β)
    (Q : MvPolynomial (Fin r) ℤ) (m : ℕ) :
    (chernPolynomialClass C sT F (MvPolynomial.rename (fun j => some (Nat.succPNat j.val)) Q)).capFamily d m β =
    (chernPolynomialClass C sT G (MvPolynomial.rename (fun j => some (Nat.succPNat j.val)) Q)).capFamily d m β := by
  have hmul (a b b' : TotalChowClass C sT)
      (he : ∀ i, b.capFamily d i β = b'.capFamily d i β) (i : ℕ) :
      (a * b).capFamily d i β = (a * b').capFamily d i β := by
    rw [TotalChowClass.capFamily_mul, TotalChowClass.capFamily_mul, gradedCap_mul_apply,
      gradedCap_mul_apply]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hji := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rw [convolveTerm_of_le _ _ _ hji, convolveTerm_of_le _ _ _ hji, he]
  induction Q using MvPolynomial.induction_on generalizing m with
  | C a =>
    rw [show (MvPolynomial.C a : MvPolynomial (Fin r) ℤ) = (a : MvPolynomial (Fin r) ℤ)
      by simp, map_intCast, map_intCast, map_intCast]
  | add P Q hp hq =>
    simp only [map_add, TotalChowClass.capFamily_add, Pi.add_apply, AddMonoidHom.add_apply,
      hp, hq]
  | mul_X P j hp =>
    rw [map_mul, MvPolynomial.rename_X, map_mul, map_mul]
    refine (hmul _ _ _ (h j) m).trans ?_
    rw [(commute_chernPolynomialClass_two C sT F G _ _).eq]
    conv_rhs => rw [(commute_chernPolynomialClass_two C sT G G _ _).eq]
    exact hmul _ _ _ hp m

end HodgeAtoms.SchemeGRR
