module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.Algebra.Module.GradedModule.Finsupp
public import TauCeti.Algebra.Module.GradedModule.Internal
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_grading_public.polyGrading
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_grading_public.polyGrading.api
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_grading_public.polyDegree

@[expose] public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.QRR

variable {Γ J : Type} [AddCommMonoid Γ]








variable [LinearOrder J] (degΓ : Γ →+ ℤ) (degx : J → ℤ)



theorem polyBasis_apply (i : PolyIndex Γ degx) :
    polyBasis Γ degx i = (AddMonoidAlgebra.basis (ℕ × Γ) ℂ i.1 ⊗ₜ[ℂ]
      (MvPolynomial.basisMonomials {j : J // Even (degx j)} ℂ i.2.1 ⊗ₜ[ℂ]
        (Finsupp.basisSingleOne (R := ℂ) (ι := {j : J // Odd (degx j)})).ExteriorAlgebra i.2.2) :
      AddMonoidAlgebra ℂ (ℕ × Γ) ⊗[ℂ] BulkSuperPolynomialAlgebra ℂ degx) := by
  have h : ((AddMonoidAlgebra.basis (ℕ × Γ) ℂ).tensorProduct
      ((MvPolynomial.basisMonomials {j : J // Even (degx j)} ℂ).tensorProduct
        (Finsupp.basisSingleOne (R := ℂ) (ι := {j : J // Odd (degx j)})).ExteriorAlgebra)) i =
      AddMonoidAlgebra.basis (ℕ × Γ) ℂ i.1 ⊗ₜ[ℂ]
      (MvPolynomial.basisMonomials {j : J // Even (degx j)} ℂ i.2.1 ⊗ₜ[ℂ]
        (Finsupp.basisSingleOne (R := ℂ) (ι := {j : J // Odd (degx j)})).ExteriorAlgebra i.2.2) := by
    simp only [Module.Basis.tensorProduct_apply']
  exact h

theorem polyBasis_zero : polyBasis Γ degx ((0, 0), (0, ∅)) = 1 := by
  classical
  rw [polyBasis_apply]
  have h1 : AddMonoidAlgebra.basis (ℕ × Γ) ℂ (0, 0) = 1 := by simp; rfl
  have h2 : MvPolynomial.basisMonomials {j : J // Even (degx j)} ℂ 0 = 1 := by simp
  have h3 : (Finsupp.basisSingleOne (R := ℂ) (ι := {j : J // Odd (degx j)})).ExteriorAlgebra ∅ = 1 := by
    simp [ExteriorAlgebra.basis_apply, ExteriorAlgebra.ιMulti_family]
    rfl
  rw [h1, h2, h3]
  rfl


open Classical in
theorem polyDegree_add_union {Γ J : Type} [AddMonoid Γ] (degΓ : Γ →+ ℤ) (degx : J → ℤ)
    (a b : ℕ × Γ) (m n : {j : J // Even (degx j)} →₀ ℕ)
    (s t : Finset {j : J // Odd (degx j)}) (h : Disjoint s t) :
    polyDegree degΓ degx (a + b, (m + n, s ∪ t)) =
      polyDegree degΓ degx (a, (m, s)) + polyDegree degΓ degx (b, (n, t)) := by
  simp only [polyDegree, Prod.fst_add, Prod.snd_add, map_add]
  rw [Finsupp.sum_add_index' (by simp) (by intro a b c; push_cast; ring), Finset.sum_union h]
  push_cast
  ring

/-- The product of two basis monomials is zero if they share an odd variable, and otherwise plus or
minus the basis monomial with the exponents added. -/
theorem polyBasis_mul (a b : ℕ × Γ) (m n : {j : J // Even (degx j)} →₀ ℕ)
    (s t : Finset {j : J // Odd (degx j)}) :
    (Disjoint s t ∧
      (polyBasis Γ degx (a, (m, s)) * polyBasis Γ degx (b, (n, t)) =
          polyBasis Γ degx (a + b, (m + n, s ∪ t)) ∨
        polyBasis Γ degx (a, (m, s)) * polyBasis Γ degx (b, (n, t)) =
          -polyBasis Γ degx (a + b, (m + n, s ∪ t)))) ∨
      polyBasis Γ degx (a, (m, s)) * polyBasis Γ degx (b, (n, t)) = 0 := by
  classical
  let s' : Set.powersetCard {j : J // Odd (degx j)} s.card := ⟨s, rfl⟩
  let t' : Set.powersetCard {j : J // Odd (degx j)} t.card := ⟨t, rfl⟩
  let A := AddMonoidAlgebra.basis (ℕ × Γ) ℂ
  let X := MvPolynomial.basisMonomials {j : J // Even (degx j)} ℂ
  let Y := (Finsupp.basisSingleOne (R := ℂ) (ι := {j : J // Odd (degx j)})).ExteriorAlgebra
  have hab : A a * A b = A (a + b) := by simp [A]
  have hmn : X m * X n = X (m + n) := by simp [X]
  have hB : ∀ i : PolyIndex Γ degx, polyBasis Γ degx i =
      (A i.1 ⊗ₜ[ℂ] (X i.2.1 ⊗ₜ[ℂ] Y i.2.2) :
        AddMonoidAlgebra ℂ (ℕ × Γ) ⊗[ℂ] BulkSuperPolynomialAlgebra ℂ degx) := by
    intro i
    exact polyBasis_apply degx i
  have hmul : polyBasis Γ degx (a, (m, s)) * polyBasis Γ degx (b, (n, t)) =
      (A (a + b) ⊗ₜ[ℂ] (X (m + n) ⊗ₜ[ℂ] (Y s * Y t)) :
        AddMonoidAlgebra ℂ (ℕ × Γ) ⊗[ℂ] BulkSuperPolynomialAlgebra ℂ degx) := by
    rw [hB, hB, ← hab, ← hmn]
    change (A a ⊗ₜ[ℂ] (X m ⊗ₜ[ℂ] Y s) * A b ⊗ₜ[ℂ] (X n ⊗ₜ[ℂ] Y t) :
      AddMonoidAlgebra ℂ (ℕ × Γ) ⊗[ℂ] BulkSuperPolynomialAlgebra ℂ degx) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
  by_cases h : Disjoint s t
  · left
    refine ⟨h, ?_⟩
    have hd : Disjoint s'.val t'.val := h
    have hst : (Set.powersetCard.disjUnion hd).val = s ∪ t := Finset.disjUnion_eq_union s t h
    have hY : Y s * Y t = (Set.powersetCard.permOfDisjoint hd).sign • Y (s ∪ t) := by
      rw [← hst]
      exact ExteriorAlgebra.basis_mul_of_disjoint (Finsupp.basisSingleOne (R := ℂ)) s' t' hd
    rw [hmul, hB, hY]
    rcases Int.units_eq_one_or (Set.powersetCard.permOfDisjoint hd).sign with h1 | h1
    · left; rw [h1, one_smul]
    · right; rw [h1, Units.neg_smul, one_smul, TensorProduct.tmul_neg, TensorProduct.tmul_neg]
      rfl
  · right
    have hY : Y s * Y t = 0 :=
      ExteriorAlgebra.basis_mul_of_not_disjoint (Finsupp.basisSingleOne (R := ℂ)) s' t' h
    rw [hmul, hY, TensorProduct.tmul_zero, TensorProduct.tmul_zero]
    rfl

theorem polyBasis_mul_mem (i j : PolyIndex Γ degx) :
    polyBasis Γ degx i * polyBasis Γ degx j ∈
      (polyGrading degΓ degx).piece (polyDegree degΓ degx i + polyDegree degΓ degx j) := by
  classical
  obtain ⟨a, m, s⟩ := i
  obtain ⟨b, n, t⟩ := j
  rcases polyBasis_mul degx a b m n s t with ⟨h, key | key⟩ | key <;> rw [key]
  · have hdeg : polyDegree degΓ degx (a + b, (m + n, s ∪ t)) =
        polyDegree degΓ degx (a, (m, s)) + polyDegree degΓ degx (b, (n, t)) := by
      convert polyDegree_add_union degΓ degx a b m n s t h using 2
      congr 1
      ext x
      dsimp only
      simp only [Finset.mem_union]
    have hmem := polyBasis_mem degΓ degx (a + b, (m + n, s ∪ t))
    rw [hdeg] at hmem
    exact hmem
  · have hdeg : polyDegree degΓ degx (a + b, (m + n, s ∪ t)) =
        polyDegree degΓ degx (a, (m, s)) + polyDegree degΓ degx (b, (n, t)) := by
      convert polyDegree_add_union degΓ degx a b m n s t h using 2
      congr 1
      ext x
      dsimp only
      simp only [Finset.mem_union]
    have hmem := polyBasis_mem degΓ degx (a + b, (m + n, s ∪ t))
    rw [hdeg] at hmem
    exact Submodule.neg_mem _ hmem
  · exact Submodule.zero_mem _


end HodgeAtoms.QRR
