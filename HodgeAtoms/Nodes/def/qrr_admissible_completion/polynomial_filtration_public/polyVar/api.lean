module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_grading
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_filtration_private.helpers_0
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_filtration_public.polyVar
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_grading_public.polyGrading
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_grading_public.polyGrading.api
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.IsConnected
public import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.UniformSpace.Basic
import Mathlib.Topology.UniformSpace.Cauchy
import all HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_filtration_public.polyVar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkGenerator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkGenerator

@[expose] public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.QRR





variable {Γ J : Type} [AddCommMonoid Γ] (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)




variable [LinearOrder J] (degΓ : Γ →+ ℤ)






omit [LinearOrder J] in
theorem polyVar_eq (j : J) :
    polyVar Γ degx j = ((1 : AddMonoidAlgebra ℂ (ℕ × Γ)) ⊗ₜ[ℂ] bulkGenerator ℂ degx j :
      Poly Γ degx) := by
  rfl

theorem polyVar_mem (j : J) :
    polyVar Γ degx j ∈ (polyGrading degΓ degx).piece (degx j) := by
  classical
  have h1 : AddMonoidAlgebra.basis (ℕ × Γ) ℂ (0, 0) = 1 := by simp; rfl
  by_cases hj : Even (degx j)
  · have h := polyBasis_mem degΓ degx ((0, 0), (Finsupp.single ⟨j, hj⟩ 1, ∅))
    have e : polyBasis Γ degx ((0, 0), (Finsupp.single ⟨j, hj⟩ 1, ∅)) = polyVar Γ degx j := by
      rw [polyBasis_apply, extBasis_empty, h1]
      have h2 : MvPolynomial.basisMonomials {j : J // Even (degx j)} ℂ (Finsupp.single ⟨j, hj⟩ 1) =
        MvPolynomial.X ⟨j, hj⟩ := by simp [MvPolynomial.X]
      rw [h2, polyVar, bulkGenerator, dite_eq_left hj]
    rw [e] at h
    simpa [polyDegree] using h
  · have h := polyBasis_mem degΓ degx ((0, 0), (0, {⟨j, Int.not_even_iff_odd.mp hj⟩}))
    have e : polyBasis Γ degx ((0, 0), (0, {⟨j, Int.not_even_iff_odd.mp hj⟩})) =
        polyVar Γ degx j := by
      rw [polyBasis_apply, extBasis_singleton, h1]
      have h2 : MvPolynomial.basisMonomials {j : J // Even (degx j)} ℂ 0 = 1 := by simp
      rw [h2, polyVar, bulkGenerator, dite_eq_right hj]
    rw [e] at h
    simpa [polyDegree] using h



end HodgeAtoms.QRR
