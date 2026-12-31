module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.Algebra.Module.GradedModule.Finsupp
public import TauCeti.Algebra.Module.GradedModule.Internal
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_grading
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_grading_public.polyGrading
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_grading_public.polyGrading.api

@[expose] public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.QRR

variable {Γ J : Type} [AddCommMonoid Γ]








variable [LinearOrder J] (degΓ : Γ →+ ℤ) (degx : J → ℤ)









theorem poly_mul_mem (u v : ℤ) (x : (polyGrading degΓ degx).piece u)
    (y : (polyGrading degΓ degx).piece v) :
    (x : Poly Γ degx) * y ∈ (polyGrading degΓ degx).piece (u + v) := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, hy⟩ := y
  rw [polyGrading_piece_eq_span] at hx hy
  have h := Submodule.mul_mem_mul hx hy
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_le.mpr ?_ h
  rintro _ ⟨_, ⟨i, rfl, rfl⟩, _, ⟨j, rfl, rfl⟩, rfl⟩
  exact polyBasis_mul_mem degΓ degx i j

end HodgeAtoms.QRR
