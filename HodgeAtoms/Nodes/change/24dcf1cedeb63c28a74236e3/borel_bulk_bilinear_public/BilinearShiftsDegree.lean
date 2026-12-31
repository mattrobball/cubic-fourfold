module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations.homogeneous_module_completion
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.DirectSum.Basis
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Valuation.ValuationRing
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.RingTheory.Ideal.AssociatedGraded

@[expose] public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.EquivariantLoop

open BlowupCoefficientRings NativeFilteredGradedModuleCompletion

section Tensor

variable {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
  {A : Type} [AddCommGroup A] [Module ℂ A] (p : ℤ → Submodule ℂ A)



variable {V₁ V₂ V₃ : ℕ → Type} [∀ n, AddCommGroup (V₁ n)] [∀ n, Module ℂ (V₁ n)]
  [∀ n, AddCommGroup (V₂ n)] [∀ n, Module ℂ (V₂ n)]
  [∀ n, AddCommGroup (V₃ n)] [∀ n, Module ℂ (V₃ n)]

/-- A bilinear map of graded vector spaces shifts degrees by `c`: on elements of degrees `k` and
`l` it is homogeneous of degree `k + l + c`, and zero when that degree is negative. -/
def BilinearShiftsDegree (h : (⨁ n, V₁ n) →ₗ[ℂ] (⨁ n, V₂ n) →ₗ[ℂ] (⨁ n, V₃ n)) (c : ℤ) : Prop :=
  ∀ (k l : ℕ) (a : V₁ k) (b : V₂ l),
    h (DirectSum.lof ℂ ℕ V₁ k a) (DirectSum.lof ℂ ℕ V₂ l b) = 0 ∨
      ∃ (n : ℕ) (_ : (n : ℤ) = k + l + c) (e : V₃ n),
        h (DirectSum.lof ℂ ℕ V₁ k a) (DirectSum.lof ℂ ℕ V₂ l b) = DirectSum.lof ℂ ℕ V₃ n e

end Tensor

section Bilinear














end Bilinear

end HodgeAtoms.EquivariantLoop
