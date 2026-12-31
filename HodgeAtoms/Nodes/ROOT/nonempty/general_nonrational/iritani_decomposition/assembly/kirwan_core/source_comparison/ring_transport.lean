module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Data.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.source_comparison.block_transport

/-!
The comparison map of two invertible matrices, carried along a ring isomorphism that keeps the
coefficients.
-/

public section

namespace HodgeAtoms

/-- Two invertible matrices `A` and `Φ` over a ring give, along a ring isomorphism `e` that keeps the
coefficients and a bijection of the index sets, a linear equivalence `Ψ` that sends the columns of
`A` to those of `Φ`; its value on a basis vector has the coefficients of that of `Φ * A⁻¹`. -/
theorem exists_transported_sourceComparison {R R' K K' M I : Type} [Ring R] [Ring R'] [Fintype K]
    [DecidableEq K] [Fintype K'] [DecidableEq K'] (e : R ≃+* R') (ι : K ≃ K')
    (cf : M → I → ℕ → ℤ → R → ℂ) (cf' : M → I → ℕ → ℤ → R' → ℂ)
    (he : ∀ β ν z k x, cf' β ν z k (e x) = cf β ν z k x)
    (A Φ : Module.End R (K → R)) (hA : IsUnit A) (hΦ : IsUnit Φ) :
    ∃ (Ψ : (K' → R') ≃ₗ[R'] (K' → R')) (a φ : K' → K' → R'),
      (∀ j i β ν z k, cf' β ν z k (a j i) =
        cf β ν z k (A (Pi.basisFun R K (ι.symm j)) (ι.symm i))) ∧
      (∀ j i β ν z k, cf' β ν z k (φ j i) =
        cf β ν z k (Φ (Pi.basisFun R K (ι.symm j)) (ι.symm i))) ∧
      (∀ j, Ψ (a j) = φ j) ∧
      (∀ j i β ν z k, cf' β ν z k (Pi.basisFun R' K' j i) =
        cf β ν z k (Pi.basisFun R K (ι.symm j) (ι.symm i))) ∧
      ∀ j i β ν z k, cf' β ν z k (Ψ (Pi.basisFun R' K' j) i) =
        cf β ν z k ((Φ * Ring.inverse A) (Pi.basisFun R K (ι.symm j)) (ι.symm i)) := by
  obtain ⟨Ψ, h1, h2⟩ := exists_linearEquiv_of_isUnit_columns e ι A Φ hA hΦ
  have hb : ∀ j i, Pi.basisFun R' K' j i = e (Pi.basisFun R K (ι.symm j) (ι.symm i)) := by
    intro j i
    rw [Pi.basisFun_apply, Pi.basisFun_apply, Pi.single_apply, Pi.single_apply]
    by_cases h : i = j
    · rw [if_pos h, if_pos (congrArg ι.symm h), map_one]
    · rw [if_neg h, if_neg fun h' => h (ι.symm.injective h'), map_zero]
  refine ⟨Ψ, fun j i => e (A (Pi.basisFun R K (ι.symm j)) (ι.symm i)),
    fun j i => e (Φ (Pi.basisFun R K (ι.symm j)) (ι.symm i)), fun j i β ν z k => he _ _ _ _ _,
    fun j i β ν z k => he _ _ _ _ _, fun j => ?_, fun j i β ν z k => ?_, fun j i β ν z k => ?_⟩
  · have h := h1 (ι.symm j)
    simp only [Pi.basisFun_apply]
    exact h
  · rw [hb, he]
  · have h : (fun k => e.symm (Pi.basisFun R' K' j (ι k))) = Pi.basisFun R K (ι.symm j) := by
      funext k
      rw [hb, e.symm_apply_apply, ι.symm_apply_apply]
    rw [h2, he, h]

end HodgeAtoms
