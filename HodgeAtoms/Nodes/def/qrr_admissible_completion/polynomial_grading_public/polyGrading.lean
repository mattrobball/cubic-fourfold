module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.Algebra.Module.GradedModule.Finsupp
public import TauCeti.Algebra.Module.GradedModule.Internal
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_grading_public.polyBasis
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_grading_public.polyDegree

public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.QRR

variable {Γ J : Type} [AddCommMonoid Γ]







/-- The total-degree grading of `P`: the degree-`w` piece is spanned by the basis monomials of
degree `w`. -/
def polyGrading [LinearOrder J] (degΓ : Γ →+ ℤ) (degx : J → ℤ) :
    TauCeti.InternalGrading ℂ (Poly Γ degx) ℤ :=
  (TauCeti.InternalGrading.finsupp ℂ (polyDegree degΓ degx)).map (polyBasis Γ degx).repr.symm











end HodgeAtoms.QRR
