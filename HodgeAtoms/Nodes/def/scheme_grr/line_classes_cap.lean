module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scheme_grr.line_operator
public import HodgeAtoms.Nodes.«def».scheme_grr.operations
import HodgeAtoms.Nodes.«def».scheme_grr.line_operator.api
import HodgeAtoms.Nodes.«def».scheme_grr.operations.api
import StacksFrontier.AlgebraicGeometry.WeilDeRham.FieldBaseChangeChow

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open scoped TensorProduct

universe u

namespace HodgeAtoms.SchemeGRR

variable (C : ChowSituation.{u}) {X : Scheme.{u}} (sX : X ⟶ C.S) [LocallyOfFiniteType sX]

/-- The degree `k` part of the `k`-th power of the first Chern class, capped with a rational
coefficient, is that coefficient times the `k`-th power of the degree `1` cap. -/
theorem cap_pow_firstChern (E : X.Modules)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} E]
    (a : ℚ) (k : ℕ) :
    rationalChowCap C (gysinSystemOfInvertible C) sX k
        (a ⊗ₜ[ℤ] ((TotalChowClass.homComponent 1 (totalChernClassOfModule C sX E)) ^ k) k) =
      a • (rationalChowCap C (gysinSystemOfInvertible C) sX 1
        ((1 : ℚ) ⊗ₜ[ℤ] (TotalChowClass.homComponent 1 (totalChernClassOfModule C sX E)) 1)) ^ k := by
  set c1 := TotalChowClass.homComponent 1 (totalChernClassOfModule C sX E) with hc1
  have hc1hom : ∀ j : ℕ, j ≠ 1 → c1 j = 0 :=
    TotalChowClass.isHomogeneous_homComponent 1 _
  induction k with
  | zero =>
    have h1 : (a ⊗ₜ[ℤ] ((1 : TotalChowClass C sX) 0)) =
        a • ((1 : ℚ) ⊗ₜ[ℤ] (1 : TotalChowClass C sX) 0) :=
      TensorProduct.tmul_eq_smul_one_tmul a _
    simp only [pow_zero]
    rw [h1, map_smul, Stacks.WeilDeRham.rationalChowCap_one_zero]
  | succ k ih =>
    have hmul : rationalChowCap C (gysinSystemOfInvertible C) sX (k + 1)
          (a ⊗ₜ[ℤ] ((c1 ^ k * c1) (k + 1))) =
        ∑ j ∈ Finset.range (k + 2),
          rationalChowCap C (gysinSystemOfInvertible C) sX ((k + 1 - j : ℕ) : ℤ)
              (a ⊗ₜ[ℤ] (c1 ^ k) (k + 1 - j)) *
            rationalChowCap C (gysinSystemOfInvertible C) sX (j : ℤ)
              ((1 : ℚ) ⊗ₜ[ℤ] c1 j) := by
      have h := rationalChowCap_tmul_mul_apply C sX (c1 ^ k) c1 a (1 : ℚ) (k + 1)
      rwa [mul_one] at h
    calc rationalChowCap C (gysinSystemOfInvertible C) sX ((k + 1 : ℕ) : ℤ)
          (a ⊗ₜ[ℤ] ((c1 ^ (k + 1)) (k + 1)))
        = rationalChowCap C (gysinSystemOfInvertible C) sX ((k + 1 : ℕ) : ℤ)
          (a ⊗ₜ[ℤ] ((c1 ^ k * c1) (k + 1))) := by rw [pow_succ]
      _ = ∑ j ∈ Finset.range (k + 2),
          rationalChowCap C (gysinSystemOfInvertible C) sX ((k + 1 - j : ℕ) : ℤ)
              (a ⊗ₜ[ℤ] (c1 ^ k) (k + 1 - j)) *
            rationalChowCap C (gysinSystemOfInvertible C) sX (j : ℤ)
              ((1 : ℚ) ⊗ₜ[ℤ] c1 j) := hmul
      _ = rationalChowCap C (gysinSystemOfInvertible C) sX (k : ℤ)
            (a ⊗ₜ[ℤ] (c1 ^ k) k) *
          rationalChowCap C (gysinSystemOfInvertible C) sX 1
            ((1 : ℚ) ⊗ₜ[ℤ] c1 1) := by
        rw [Finset.sum_eq_single 1]
        · simp
        · intro j _ hj
          have hz : ((1 : ℚ) ⊗ₜ[ℤ] c1 j) = 0 := by
            rw [hc1hom j hj]
            exact TensorProduct.tmul_zero _ (1 : ℚ)
          rw [hz, map_zero, mul_zero]
        · intro hmem
          exfalso
          exact hmem (Finset.mem_range.2 (by omega))
      _ = (a • (rationalChowCap C (gysinSystemOfInvertible C) sX 1
            ((1 : ℚ) ⊗ₜ[ℤ] c1 1)) ^ k) *
          rationalChowCap C (gysinSystemOfInvertible C) sX 1
            ((1 : ℚ) ⊗ₜ[ℤ] c1 1) := by
        rw [ih]
      _ = a • (rationalChowCap C (gysinSystemOfInvertible C) sX 1
            ((1 : ℚ) ⊗ₜ[ℤ] c1 1)) ^ (k + 1) := by
        rw [pow_succ, smul_mul_assoc]

/-- Evaluating a scalar multiple of a power of the single variable at a finite locally free
module gives that scalar tensor the corresponding power of its first Chern class. -/
theorem chernEval_C_mul_X_pow (E : X.Modules)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} E]
    (a : ℚ) (k : ℕ) :
    chernEval C sX E (MvPolynomial.C a * MvPolynomial.X (0 : Fin 1) ^ k) =
      a ⊗ₜ[ℤ] ((TotalChowClass.homComponent 1 (totalChernClassOfModule C sX E)) ^ k) := by
  rw [chernEval_eq, MvPolynomial.C_mul_X_pow_eq_monomial, MvPolynomial.support_monomial]
  by_cases ha : a = 0
  · simp [ha]
  · rw [ite_eq_right ha, Finset.sum_singleton]
    have hmap : (Finsupp.single (0 : Fin 1) k).mapDomain
          (fun i => some (Nat.succPNat i.val)) =
        Finsupp.single (some 1) k := by
      have h1 : Nat.succPNat (0 : Fin 1).val = 1 := Subtype.ext rfl
      rw [Finsupp.mapDomain_single, h1]
    rw [hmap, ← MvPolynomial.X_pow_eq_monomial, map_pow, chernPolynomialClass_X_some]
    simp [MvPolynomial.coeff_monomial]

/-- The operator of a line bundle is the cap product with its first Chern class in degree `1`. -/
theorem lineCap_eq_cap (E : X.Modules)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} E] :
    lineCap C sX E =
      rationalChowCap C (gysinSystemOfInvertible C) sX 1
        ((1 : ℚ) ⊗ₜ[ℤ] (TotalChowClass.homComponent 1 (totalChernClassOfModule C sX E)) 1) := by
  have h : chernEval C sX E (MvPolynomial.X (0 : Fin 1)) =
      (1 : ℚ) ⊗ₜ[ℤ] ((TotalChowClass.homComponent 1 (totalChernClassOfModule C sX E)) ^ 1) := by
    have h1 := chernEval_C_mul_X_pow C sX E (1 : ℚ) 1
    simpa using h1
  rw [lineCap_eq, h, totalCap_tmul, pow_one]
  rfl

end HodgeAtoms.SchemeGRR
