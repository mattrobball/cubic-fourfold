module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.Algebra.Module.GradedModule.Finsupp
public import TauCeti.Algebra.Module.GradedModule.Internal
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_grading_public.polyGrading
import all HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_grading_public.polyGrading
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_grading_public.polyDegree

@[expose] public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.QRR

variable {Γ J : Type} [AddCommMonoid Γ]








variable [LinearOrder J] (degΓ : Γ →+ ℤ) (degx : J → ℤ)

theorem polyBasis_mem (i : PolyIndex Γ degx) :
    polyBasis Γ degx i ∈ (polyGrading degΓ degx).piece (polyDegree degΓ degx i) := by
  rw [polyGrading, TauCeti.InternalGrading.mem_map_piece_iff]
  simp only [LinearEquiv.symm_symm, Module.Basis.repr_self]
  exact TauCeti.InternalGrading.single_mem_finsupp_piece _ _

theorem polyGrading_piece_eq_span (w : ℤ) :
    (polyGrading degΓ degx).piece w =
      Submodule.span ℂ (polyBasis Γ degx '' {i | polyDegree degΓ degx i = w}) := by
  apply le_antisymm
  · intro x hx
    rw [polyGrading, TauCeti.InternalGrading.mem_map_piece_iff,
      TauCeti.InternalGrading.mem_finsupp_piece_iff] at hx
    rw [← (polyBasis Γ degx).linearCombination_repr x]
    exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i, hx i (Finsupp.mem_support_iff.mp hi), rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl, rfl⟩
    exact polyBasis_mem degΓ degx i








end HodgeAtoms.QRR
