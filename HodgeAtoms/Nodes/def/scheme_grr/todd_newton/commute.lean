module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scheme_grr.operations
import HodgeAtoms.Nodes.«def».scheme_grr.operations.api
import HodgeAtoms.Nodes.«def».scheme_grr.todd_newton.commute.chernPolynomial_commute
import HodgeAtoms.Nodes.«def».scheme_grr.todd_newton.commute.monomial_homogeneous
import HodgeAtoms.Nodes.«def».scheme_grr.todd_newton.commute.cap_tmul_commute
import HodgeAtoms.Nodes.«def».scheme_grr.todd_newton.commute.powerSum_commute
import StacksFrontier.AlgebraicGeometry.Chow.RationalIntersection.ChernCharacterVectorBundle
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.PowerSumComplex

public section

open AlgebraicGeometry CategoryTheory Stacks Stacks.Chow
open scoped TensorProduct

universe u

namespace HodgeAtoms.SchemeGRR

/-- The multiplicative classes of two bundles commute. -/
@[blueprint "scheme_grr.total_cap_commute"]
theorem totalCap_chernEval_commute (C : ChowSituation.{u}) {X : Scheme.{u}} (sX : X ⟶ C.S)
    [LocallyOfFiniteType sX] (E F : X.Modules)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} E]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} F] {r s : ℕ}
    (P : MvPolynomial (Fin r) ℚ) (Q : MvPolynomial (Fin s) ℚ) (p q : ℕ) :
    Commute (totalCap C sX p (chernEval C sX E P)) (totalCap C sX q (chernEval C sX F Q)) := by
  have hexp : ∀ (deg : ℕ) {r : ℕ} (G : X.Modules)
      [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} G]
      (P : MvPolynomial (Fin r) ℚ),
      totalCap C sX deg (chernEval C sX G P) =
        ∑ m ∈ P.support, rationalChowCap C (gysinSystemOfInvertible C) sX deg
          ((P.coeff m) ⊗ₜ[ℤ] (chernPolynomialClass C sX G
            (MvPolynomial.monomial (m.mapDomain fun i => some (Nat.succPNat i.val)) 1)) deg) := by
    intro deg r G _ P
    have hsum : ∀ {ι : Type} (s : Finset ι) (f : ι → rationalTotalChowClass C sX),
        totalCap C sX deg (∑ i ∈ s, f i) = ∑ i ∈ s, totalCap C sX deg (f i) := by
      intro ι s f
      classical
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        rw [totalCap_eq, map_zero, map_zero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, totalCap_add, ih, Finset.sum_insert ha]
    rw [chernEval_eq, hsum]
    exact Finset.sum_congr rfl fun m _ => totalCap_tmul C sX deg _ _
  rw [hexp p E P, hexp q F Q]
  refine Commute.sum_left _ _ _ fun m _ => Commute.sum_right _ _ _ fun n _ => ?_
  exact commute_rationalChowCap_tmul_of_isHomogeneous_commute C sX
    (isHomogeneous_chernPolynomialClass_monomial_mapDomain C sX E m)
    (isHomogeneous_chernPolynomialClass_monomial_mapDomain C sX F n)
    (commute_chernPolynomialClass_two C sX E F _ _) p q _ _

/-- The Chern character of one bundle commutes with the multiplicative classes of another. -/
@[blueprint "scheme_grr.chern_character_commute"]
theorem chernCharacter_chernEval_commute (C : ChowSituation.{u}) {X : Scheme.{u}} (sX : X ⟶ C.S)
    [LocallyOfFiniteType sX] (E F : X.Modules)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} E]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} F] {s : ℕ}
    (Q : MvPolynomial (Fin s) ℚ) (p q : ℕ) :
    Commute (rationalChowCap C (gysinSystemOfInvertible C) sX p
        (chernCharacterOfFiniteLocallyFree C sX E p))
      (totalCap C sX q (chernEval C sX F Q)) := by
  have hexp : ∀ (deg : ℕ) {s : ℕ} (G : X.Modules)
      [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} G]
      (Q : MvPolynomial (Fin s) ℚ),
      totalCap C sX deg (chernEval C sX G Q) =
        ∑ m ∈ Q.support, rationalChowCap C (gysinSystemOfInvertible C) sX deg
          ((Q.coeff m) ⊗ₜ[ℤ] (chernPolynomialClass C sX G
            (MvPolynomial.monomial (m.mapDomain fun i => some (Nat.succPNat i.val)) 1)) deg) := by
    intro deg s G _ Q
    have hsum : ∀ {ι : Type} (t : Finset ι) (f : ι → rationalTotalChowClass C sX),
        totalCap C sX deg (∑ i ∈ t, f i) = ∑ i ∈ t, totalCap C sX deg (f i) := by
      intro ι t f
      classical
      induction t using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        rw [totalCap_eq, map_zero, map_zero]
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, totalCap_add, ih, Finset.sum_insert ha]
    rw [chernEval_eq, hsum]
    exact Finset.sum_congr rfl fun m _ => totalCap_tmul C sX deg _ _
  have hch : chernCharacterOfFiniteLocallyFree C sX E p =
      ((Nat.factorial p : ℚ)⁻¹) ⊗ₜ[ℤ] (powerSumOfFiniteLocallyFree C sX E p) p :=
    rfl
  rw [hch, hexp q F Q]
  refine Commute.sum_right _ _ _ fun n _ => ?_
  exact commute_rationalChowCap_tmul_of_isHomogeneous_commute C sX
    (isHomogeneous_powerSumOfFiniteLocallyFree C sX E p)
    (isHomogeneous_chernPolynomialClass_monomial_mapDomain C sX F n)
    (commute_powerSumOfFiniteLocallyFree_chernPolynomialClass C sX E F p _) p q _ _

end HodgeAtoms.SchemeGRR
