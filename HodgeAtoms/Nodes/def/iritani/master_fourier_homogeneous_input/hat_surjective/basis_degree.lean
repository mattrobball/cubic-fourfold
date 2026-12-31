module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Complex.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Inductions

public section

namespace HodgeAtoms

open Polynomial

/-- Coordinates in a basis over a polynomial ring are compatible with the projection to one
degree, if every monomial multiple of a basis vector is homogeneous. -/
theorem basis_repr_coeff_degree_projection {R I H : Type*} [CommRing R] [AddCommGroup H]
    [Module R[X] H] (b : Module.Basis I R[X] H) (degree : I → ℕ) (e : ℕ) (π : H →+ H)
    (hπ : ∀ (i : I) (j : ℕ) (c : R), π (monomial j c • b i) =
      if degree i + 2 * j = e then monomial j c • b i else 0) (y : H) (i : I) (j : ℕ) :
    (b.repr (π y) i).coeff j = if degree i + 2 * j = e then (b.repr y i).coeff j else 0 := by
  classical
  have hmon : ∀ (i₀ : I) (q : R[X]), (b.repr (π (q • b i₀)) i).coeff j =
      if degree i + 2 * j = e then (b.repr (q • b i₀) i).coeff j else 0 := by
    intro i₀ q
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ h₁ h₂ =>
      rw [add_smul, map_add, map_add, map_add, Finsupp.add_apply, Finsupp.add_apply, coeff_add,
        coeff_add, h₁, h₂]
      split_ifs
      · rfl
      · exact add_zero 0
    | monomial n c =>
      rw [hπ, map_smul, b.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one]
      by_cases hi : i₀ = i
      · subst hi
        rw [Finsupp.single_eq_same, coeff_monomial]
        by_cases hj : n = j
        · subst hj
          by_cases he : degree i₀ + 2 * n = e
          · rw [ite_eq_left he, ite_eq_left he, map_smul, b.repr_self, Finsupp.smul_single,
              smul_eq_mul, mul_one, Finsupp.single_eq_same, coeff_monomial]
          · rw [ite_eq_right he, ite_eq_right he, map_zero, Finsupp.zero_apply, coeff_zero]
        · rw [Finsupp.single_eq_of_ne (Ne.symm hj), ite_self]
          split_ifs
          · rw [map_smul, b.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
              Finsupp.single_eq_same, coeff_monomial, Finsupp.single_eq_of_ne (Ne.symm hj)]
          · rw [map_zero, Finsupp.zero_apply, coeff_zero]
      · rw [Finsupp.single_eq_of_ne (Ne.symm hi), coeff_zero, ite_self]
        split_ifs
        · rw [map_smul, b.repr_self, Finsupp.smul_single, Finsupp.single_eq_of_ne (Ne.symm hi),
            coeff_zero]
        · rw [map_zero, Finsupp.zero_apply, coeff_zero]
  rw [← b.linearCombination_repr y, Finsupp.linearCombination_apply]
  generalize b.repr y = c
  induction c using Finsupp.induction_linear with
  | zero =>
    rw [Finsupp.sum_zero_index, map_zero, map_zero, Finsupp.zero_apply, coeff_zero, ite_self]
  | add c₁ c₂ h₁ h₂ =>
    rw [Finsupp.sum_add_index' (h := fun i a => a • b i) (fun i => zero_smul _ _)
      (fun i a₁ a₂ => add_smul _ _ _), map_add,
      map_add, map_add, Finsupp.add_apply, Finsupp.add_apply, coeff_add, coeff_add, h₁, h₂]
    split_ifs
    · rfl
    · exact add_zero 0
  | single i₀ q =>
    rw [Finsupp.sum_single_index (h := fun i a => a • b i) (zero_smul _ _)]
    exact hmon i₀ q

/-- If `x` lies in one degree, the nonzero coefficients of its coordinates have that degree. -/
theorem basis_repr_coeff_degree_eq {R I H : Type*} [CommRing R] [AddCommGroup H]
    [Module R[X] H] (b : Module.Basis I R[X] H) (degree : I → ℕ) (e : ℕ) (π : H →+ H)
    (hπ : ∀ (i : I) (j : ℕ) (c : R), π (monomial j c • b i) =
      if degree i + 2 * j = e then monomial j c • b i else 0) (x : H) (hx : π x = x) (i : I)
    (j : ℕ) (h : (b.repr x i).coeff j ≠ 0) : degree i + 2 * j = e := by
  by_contra hne
  have h1 := basis_repr_coeff_degree_projection b degree e π hπ x i j
  rw [hx, ite_eq_right hne] at h1
  exact h h1

/-- The coordinates of a polynomial over a module with a basis: a finitely supported family with
the coordinates of the coefficients as values, whose sum is the polynomial. -/
theorem exists_loop_coordinates {A I H : Type*} [CommRing A] [Finite I] [Ring H] [Module A H]
    (b : Module.Basis I A H) (P : H[X]) :
    ∃ c : (I × ℕ) →₀ A, (∀ i z, c (i, z) = b.repr (P.coeff z) i) ∧
      (c.sum fun t a => C (a • b t.1) * X ^ t.2) = P := by
  classical
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ h₁ h₂ =>
    obtain ⟨c₁, h₁, h₁'⟩ := h₁
    obtain ⟨c₂, h₂, h₂'⟩ := h₂
    refine ⟨c₁ + c₂, fun i z => ?_, ?_⟩
    · rw [Finsupp.add_apply, h₁, h₂, coeff_add, map_add, Finsupp.add_apply]
    · rw [Finsupp.sum_add_index' (fun t => by rw [zero_smul, C_0, zero_mul])
        (fun t a₁ a₂ => by rw [add_smul, C_add, add_mul]), h₁', h₂']
  | monomial n h =>
    refine ⟨(b.repr h).mapDomain fun i => (i, n), fun i z => ?_, ?_⟩
    · have hinj : Function.Injective fun i : I => (i, n) := fun a a' h => congrArg Prod.fst h
      rw [coeff_monomial]
      by_cases hz : n = z
      · subst hz
        rw [Finsupp.single_eq_same]
        exact Finsupp.mapDomain_apply_of_injective hinj _ _
      · rw [Finsupp.single_eq_of_ne (Ne.symm hz), map_zero, Finsupp.zero_apply]
        exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨a, ha⟩ => hz (congrArg Prod.snd ha)
    · rw [Finsupp.sum_mapDomain_index (fun t => by rw [zero_smul, C_0, zero_mul])
        (fun t a₁ a₂ => by rw [add_smul, C_add, add_mul]), ← C_mul_X_pow_eq_monomial]
      conv_rhs => rw [← b.linearCombination_repr h, Finsupp.linearCombination_apply, Finsupp.sum,
        map_sum, Finset.sum_mul]
      rfl

end HodgeAtoms
