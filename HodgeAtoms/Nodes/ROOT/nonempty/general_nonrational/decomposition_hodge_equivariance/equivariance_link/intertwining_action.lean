module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.equivariance_clause_public.IsDecompositionIntertwining
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.TensorProduct.Free

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- If the matrix of `ρ` intertwines a decomposition with `M₁` and `M₂`, then `ρ` itself intertwines
the decomposition with the endomorphisms of these matrices. -/
theorem IsDecompositionIntertwining.exists_action {V V₁ V₂ J J₁ J₂ : Type} {m : ℕ}
    [AddCommGroup V] [Module ℚ V] [AddCommGroup V₁] [Module ℚ V₁] [AddCommGroup V₂] [Module ℚ V₂]
    [Fintype J] [dJ : DecidableEq J] [Fintype J₁] [Fintype J₂]
    (φ : Module.Basis J ℚ V) (φ₁ : Module.Basis J₁ ℚ V₁) (φ₂ : Module.Basis J₂ ℚ V₂)
    (d₁ : V₁ →ₗ[ℚ] V) (d₂ : Fin m → V₂ →ₗ[ℚ] V)
    (M : Matrix J J ℂ) (M₁ : Matrix J₁ J₁ ℂ) (M₂ : Matrix J₂ J₂ ℂ)
    (h : IsDecompositionIntertwining φ φ₁ φ₂ d₁ d₂ M M₁ M₂)
    (ρ : (ℂ ⊗[ℚ] V) ≃ₗ[ℂ] (ℂ ⊗[ℚ] V))
    (hρ : LinearMap.toMatrix (Algebra.TensorProduct.basis ℂ φ) (Algebra.TensorProduct.basis ℂ φ)
      ρ.toLinearMap = M) :
    ∃ (T₁ : (ℂ ⊗[ℚ] V₁) →ₗ[ℂ] (ℂ ⊗[ℚ] V₁)) (T₂ : (ℂ ⊗[ℚ] V₂) →ₗ[ℂ] (ℂ ⊗[ℚ] V₂)),
      (∀ a, ρ.toLinearMap (Algebra.TensorProduct.basis ℂ φ a) =
        ∑ j, M j a • Algebra.TensorProduct.basis ℂ φ j) ∧
      (∀ a, T₁ (Algebra.TensorProduct.basis ℂ φ₁ a) =
        ∑ j, M₁ j a • Algebra.TensorProduct.basis ℂ φ₁ j) ∧
      (∀ a, T₂ (Algebra.TensorProduct.basis ℂ φ₂ a) =
        ∑ j, M₂ j a • Algebra.TensorProduct.basis ℂ φ₂ j) ∧
      ∀ (x : ℂ ⊗[ℚ] V₁) (y : Fin m → ℂ ⊗[ℚ] V₂),
        ρ.toLinearMap (d₁.baseChange ℂ x + ∑ j, (d₂ j).baseChange ℂ (y j)) =
          d₁.baseChange ℂ (T₁ x) + ∑ j, (d₂ j).baseChange ℂ (T₂ (y j)) := by
  let e₁ : DecidableEq J₁ := Classical.decEq J₁
  let e₂ : DecidableEq J₂ := Classical.decEq J₂
  have key : ρ.toLinearMap = (letI := Classical.decEq J
      Matrix.toLin (Algebra.TensorProduct.basis ℂ φ) (Algebra.TensorProduct.basis ℂ φ) M) := by
    rw [← hρ, Subsingleton.elim (Classical.decEq J) dJ]
    exact (Matrix.toLin_toMatrix _ _ _).symm
  refine ⟨_, _, fun a => ?_, fun a => Matrix.toLin_self _ _ M₁ a, fun a => Matrix.toLin_self _ _ M₂ a,
    fun x y => (LinearMap.congr_fun key _).trans (h x y)⟩
  rw [← hρ]
  simp only [LinearMap.toMatrix_apply]
  exact (Module.Basis.sum_repr _ _).symm

end HodgeAtoms
