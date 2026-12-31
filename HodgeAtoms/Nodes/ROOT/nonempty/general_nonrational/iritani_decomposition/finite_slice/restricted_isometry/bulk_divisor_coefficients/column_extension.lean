module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.Analysis.Complex.Basic

public section
open scoped TensorProduct

namespace HodgeAtoms

/-- A single block of the finite slice matrix intertwines on all sections if
it intertwines on the source basis and the operators have a common twisted
Leibniz rule. All coefficients multiply matrix entries on the left. -/
theorem finiteSlice_intertwining_of_columns
    {A H V K L : Type*} [Ring A] [Algebra ℂ A]
    [AddCommGroup H] [Module ℂ H] [AddCommGroup V] [Module ℂ V]
    [Fintype K] [Fintype L]
    (b : Module.Basis K ℂ H) (v : L → V) (ψ : L → K → A)
    (D P : A → A)
    (T : (H ⊗[ℂ] A) →+ (H ⊗[ℂ] A)) (U : (V ⊗[ℂ] A) →+ (V ⊗[ℂ] A)) :
    let e := TensorProduct.comm ℂ H A
    let f := TensorProduct.comm ℂ V A
    let col (k : K) := ∑ i, v i ⊗ₜ[ℂ] ψ i k
    let source (s : K → A) := ∑ k, b k ⊗ₜ[ℂ] s k
    let target (s : K → A) := ∑ i, v i ⊗ₜ[ℂ] ∑ k, s k * ψ i k
    (∀ a x, e (T (e.symm (a • e x))) = D a • e x + P a • e (T x)) →
    (∀ a y, f (U (f.symm (a • f y))) = D a • f y + P a • f (U y)) →
    (∀ k, ∃ t, T (b k ⊗ₜ[ℂ] (1 : A)) = source t ∧ U (col k) = target t) →
    ∀ s t, T (source s) = source t → U (target s) = target t := by
  intro e f col source target hT hU hcol s t hs
  let β := Algebra.TensorProduct.basis A b
  let F := β.constr ℕ fun k => f (col k)
  have hβ (k : K) : e (b k ⊗ₜ[ℂ] (1 : A)) = β k := by
    dsimp only [β]
    rw [Algebra.TensorProduct.basis_apply]
    exact TensorProduct.comm_tmul _ _ _ _ _
  have hF (k : K) : F (β k) = f (col k) := β.constr_basis ℕ _ k
  have hsrc (a : A) (k : K) : e (b k ⊗ₜ[ℂ] a) = a • β k := by
    dsimp only [β, e]
    rw [TensorProduct.comm_tmul, Algebra.TensorProduct.basis_apply,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hmat (r : K → A) : F (e (source r)) = f (target r) := by
    simp only [source, target, map_sum, hsrc, map_smul, hF, col, Finset.smul_sum,
      TensorProduct.tmul_sum]
    rw [Finset.sum_comm]
    simp only [f, TensorProduct.comm_tmul, TensorProduct.smul_tmul', smul_eq_mul]
  have hk (a : A) (k : K) :
      F (e (T (b k ⊗ₜ[ℂ] a))) = f (U (f.symm (a • f (col k)))) := by
    obtain ⟨r, hr, hr'⟩ := hcol k
    have hx := hT a (b k ⊗ₜ[ℂ] (1 : A))
    rw [hβ, ← hsrc, e.symm_apply_apply, hr] at hx
    rw [hx, map_add, map_smul, map_smul, hF, hmat, hU, hr']
  have ht : target s = ∑ k, f.symm (s k • f (col k)) := by
    apply f.injective
    rw [← hmat]
    simp only [source, map_sum, hsrc, map_smul, hF, f.apply_symm_apply]
  apply f.injective
  rw [← hmat t, ← hs, ht]
  simp only [source, map_sum, hk]

end HodgeAtoms
