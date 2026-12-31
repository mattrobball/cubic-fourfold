module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.RingTheory.MvPolynomial.Basic

public section

open scoped TensorProduct
namespace HodgeAtoms.BlowupCoefficientRings

theorem bulkBasisMulDisjoint (R : Type*) [CommRing R] (d : {a : ℕ // 0 < a} → ℕ) :
    let E : Type := {a : {n : ℕ // 0 < n} // Even (d a)}
    let O : Type := {a : {n : ℕ // 0 < n} // Odd (d a)}
    let B : Module.Basis ((E →₀ ℕ) × Finset O) R
        (TensorProduct R (MvPolynomial E R) (ExteriorAlgebra R (O →₀ R))) :=
      (MvPolynomial.basisMonomials E R).tensorProduct
        (Finsupp.basisSingleOne (R := R) (ι := O)).ExteriorAlgebra
    ∀ m n : (E →₀ ℕ) × Finset O, Disjoint m.2 n.2 →
      ∃ c : ℤˣ, B m * B n = c • B (m.1 + n.1, m.2 ∪ n.2) := by
  classical
  intro E O B m n h
  let s : Set.powersetCard O m.2.card := ⟨m.2, rfl⟩
  let t : Set.powersetCard O n.2.card := ⟨n.2, rfl⟩
  have hd : Disjoint s.val t.val := h
  refine ⟨(Set.powersetCard.permOfDisjoint hd).sign, ?_⟩
  simp only [B, Module.Basis.tensorProduct_apply', Algebra.TensorProduct.tmul_mul_tmul,
    MvPolynomial.coe_basisMonomials]
  rw [MvPolynomial.monomial_mul_monomial, one_mul,
    ExteriorAlgebra.basis_mul_of_disjoint (Finsupp.basisSingleOne (R := R)) s t hd,
    TensorProduct.tmul_smul]
  congr 2; congr 1; exact Finset.disjUnion_eq_union m.2 n.2 h

theorem bulkBasisMulNondisjoint (R : Type*) [CommRing R] (d : {a : ℕ // 0 < a} → ℕ) :
    let E : Type := {a : {n : ℕ // 0 < n} // Even (d a)}
    let O : Type := {a : {n : ℕ // 0 < n} // Odd (d a)}
    let B : Module.Basis ((E →₀ ℕ) × Finset O) R
        (TensorProduct R (MvPolynomial E R) (ExteriorAlgebra R (O →₀ R))) :=
      (MvPolynomial.basisMonomials E R).tensorProduct
        (Finsupp.basisSingleOne (R := R) (ι := O)).ExteriorAlgebra
    ∀ m n : (E →₀ ℕ) × Finset O, ¬Disjoint m.2 n.2 → B m * B n = 0 := by
  classical
  intro E O B m n h
  let s : Set.powersetCard O m.2.card := ⟨m.2, rfl⟩
  let t : Set.powersetCard O n.2.card := ⟨n.2, rfl⟩
  simp only [B, Module.Basis.tensorProduct_apply', Algebra.TensorProduct.tmul_mul_tmul]
  rw [ExteriorAlgebra.basis_mul_of_not_disjoint (Finsupp.basisSingleOne (R := R)) s t h]
  simp only [TensorProduct.tmul_zero]


end HodgeAtoms.BlowupCoefficientRings
