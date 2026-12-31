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





theorem poly_one_mem : (1 : Poly Γ degx) ∈ (polyGrading degΓ degx).piece 0 := by
  have h := polyBasis_mem degΓ degx ((0, 0), (0, ∅))
  rw [polyBasis_zero] at h
  simpa [polyDegree] using h





end HodgeAtoms.QRR
