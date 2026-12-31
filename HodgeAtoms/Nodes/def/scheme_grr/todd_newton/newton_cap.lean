module

public import HodgeAtoms.Nodes.«def».scheme_grr.operations
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.PowerSumComplex
public import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.NewtonPolynomial
import HodgeAtoms.Nodes.«def».scheme_grr.todd_newton.chern_eval
import HodgeAtoms.Nodes.«def».scheme_grr.todd_newton.power_sum

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open scoped TensorProduct

universe u

namespace HodgeAtoms.SchemeGRR

/-- The degree-`j` Newton polynomial acts as `j!` times the degree-`j` Chern character. -/
theorem totalCap_chernEval_newtonMvPolynomial (C : ChowSituation.{u}) {X : Scheme.{u}}
    (sX : X ⟶ C.S) [LocallyOfFiniteType sX] (E : X.Modules)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} E] (r : ℕ)
    [AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E r] (j : ℕ) :
    totalCap C sX j (chernEval C sX E (TauCeti.newtonMvPolynomial ℚ r j)) =
      (j.factorial : ℚ) • rationalChowCap C (gysinSystemOfInvertible C) sX j
        (chernCharacterOfFiniteLocallyFree C sX E j) := by
  have hfact : (j.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hRHS : (j.factorial : ℚ) • rationalChowCap C (gysinSystemOfInvertible C) sX j
        (chernCharacterOfFiniteLocallyFree C sX E j) =
      rationalChowCap C (gysinSystemOfInvertible C) sX j
        ((1 : ℚ) ⊗ₜ[ℤ] powerSumClassOfFiniteLocallyFree C sX E j) := by
    rw [← map_smul]
    congr 2
    rw [chernCharacterOfFiniteLocallyFree, TensorProduct.smul_tmul', smul_eq_mul,
      mul_inv_cancel₀ hfact]
  have hcoeff : ∀ m : Fin r →₀ ℕ,
      (TauCeti.newtonMvPolynomial ℚ r j).coeff m =
        ((TauCeti.newtonMvPolynomial ℤ r j).coeff m : ℚ) := by
    intro m
    have h := TauCeti.map_newtonMvPolynomial (R := ℤ) (n := r) (k := j) (Int.castRingHom ℚ)
    rw [← h, MvPolynomial.coeff_map]
    rfl
  have hsupp : (TauCeti.newtonMvPolynomial ℚ r j).support =
      (TauCeti.newtonMvPolynomial ℤ r j).support := by
    ext m
    simp [MvPolynomial.mem_support_iff, hcoeff]
  have hterm : ∀ (a : ℤ) (x : chowCohomologyComponent C (gysinSystemOfInvertible C) sX (j : ℤ)),
      ((a : ℚ)) ⊗ₜ[ℤ] x = (1 : ℚ) ⊗ₜ[ℤ] (a • x) := by
    intro a x
    calc ((a : ℚ)) ⊗ₜ[ℤ] x = (a • (1 : ℚ)) ⊗ₜ[ℤ] x := by rw [← zsmul_one]
      _ = a • ((1 : ℚ) ⊗ₜ[ℤ] x) := (TensorProduct.smul_tmul' a (1 : ℚ) x).symm
      _ = (1 : ℚ) ⊗ₜ[ℤ] (a • x) := TensorProduct.smul_tmul a (1 : ℚ) x
  have hΦsum : (∑ m ∈ (TauCeti.newtonMvPolynomial ℤ r j).support,
        (TauCeti.newtonMvPolynomial ℤ r j).coeff m • chernPolynomialClass C sX E
          (MvPolynomial.monomial (m.mapDomain fun i => some (Nat.succPNat i.val)) 1)) =
      modulePowerSum C sX E r inferInstance j := by
    have h1 : (∑ m ∈ (TauCeti.newtonMvPolynomial ℤ r j).support,
          (TauCeti.newtonMvPolynomial ℤ r j).coeff m • chernPolynomialClass C sX E
            (MvPolynomial.monomial (m.mapDomain fun i => some (Nat.succPNat i.val)) 1)) =
        chernPolynomialClass C sX E
          (∑ m ∈ (TauCeti.newtonMvPolynomial ℤ r j).support,
            (TauCeti.newtonMvPolynomial ℤ r j).coeff m •
              MvPolynomial.monomial (m.mapDomain fun i => some (Nat.succPNat i.val)) 1) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_zsmul]
    have h2 : (∑ m ∈ (TauCeti.newtonMvPolynomial ℤ r j).support,
          (TauCeti.newtonMvPolynomial ℤ r j).coeff m •
            MvPolynomial.monomial (m.mapDomain fun i => some (Nat.succPNat i.val)) 1) =
        MvPolynomial.rename (fun i : Fin r => some (Nat.succPNat i.val))
          (TauCeti.newtonMvPolynomial ℤ r j) := by
      conv_rhs => rw [MvPolynomial.as_sum (TauCeti.newtonMvPolynomial ℤ r j)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [MvPolynomial.rename_monomial, zsmul_eq_mul,
        show (((TauCeti.newtonMvPolynomial ℤ r j).coeff m : ℤ) :
            MvPolynomial (Option ℕ+) ℤ) =
          MvPolynomial.C ((TauCeti.newtonMvPolynomial ℤ r j).coeff m) from by simp,
        MvPolynomial.C_mul_monomial, mul_one]
    rw [h1, h2, chernPolynomialClass_eq_ofRank C sX E r]
    exact chernPolynomialClassOfRank_rename_newtonMvPolynomial_eq_modulePowerSum C sX E r j
  have hsum : (∑ m ∈ (TauCeti.newtonMvPolynomial ℤ r j).support,
        (TauCeti.newtonMvPolynomial ℤ r j).coeff m •
          TotalChowClass.componentAddHom C sX j (chernPolynomialClass C sX E
            (MvPolynomial.monomial (m.mapDomain fun i => some (Nat.succPNat i.val)) 1))) =
      powerSumClassOfFiniteLocallyFree C sX E j := by
    have hcomp_sum : (∑ m ∈ (TauCeti.newtonMvPolynomial ℤ r j).support,
          (TauCeti.newtonMvPolynomial ℤ r j).coeff m •
            TotalChowClass.componentAddHom C sX j (chernPolynomialClass C sX E
              (MvPolynomial.monomial (m.mapDomain fun i => some (Nat.succPNat i.val)) 1))) =
        TotalChowClass.componentAddHom C sX j
          (∑ m ∈ (TauCeti.newtonMvPolynomial ℤ r j).support,
            (TauCeti.newtonMvPolynomial ℤ r j).coeff m • chernPolynomialClass C sX E
              (MvPolynomial.monomial (m.mapDomain fun i => some (Nat.succPNat i.val)) 1)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_zsmul]
    rw [hcomp_sum, hΦsum]
    exact componentAddHom_modulePowerSum_eq_powerSumClass C sX E r j
  rw [hRHS, totalCap_chernEval_eq, ← map_sum]
  congr 2
  rw [hsupp]
  calc (∑ m ∈ (TauCeti.newtonMvPolynomial ℤ r j).support,
        (TauCeti.newtonMvPolynomial ℚ r j).coeff m ⊗ₜ[ℤ]
          TotalChowClass.componentAddHom C sX j (chernPolynomialClass C sX E
            (MvPolynomial.monomial (m.mapDomain fun i => some (Nat.succPNat i.val)) 1)))
      = ∑ m ∈ (TauCeti.newtonMvPolynomial ℤ r j).support,
        (1 : ℚ) ⊗ₜ[ℤ] ((TauCeti.newtonMvPolynomial ℤ r j).coeff m •
          TotalChowClass.componentAddHom C sX j (chernPolynomialClass C sX E
            (MvPolynomial.monomial (m.mapDomain fun i => some (Nat.succPNat i.val)) 1))) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [hcoeff m]
        exact hterm _ _
    _ = (1 : ℚ) ⊗ₜ[ℤ] (∑ m ∈ (TauCeti.newtonMvPolynomial ℤ r j).support,
        (TauCeti.newtonMvPolynomial ℤ r j).coeff m •
          TotalChowClass.componentAddHom C sX j (chernPolynomialClass C sX E
            (MvPolynomial.monomial (m.mapDomain fun i => some (Nat.succPNat i.val)) 1))) :=
        (TensorProduct.tmul_sum 1 _ _).symm
    _ = (1 : ℚ) ⊗ₜ[ℤ] powerSumClassOfFiniteLocallyFree C sX E j := by rw [hsum]

end HodgeAtoms.SchemeGRR
