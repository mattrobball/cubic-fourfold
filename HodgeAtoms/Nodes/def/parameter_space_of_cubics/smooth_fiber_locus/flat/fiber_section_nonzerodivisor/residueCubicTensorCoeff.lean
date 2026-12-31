module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.TensorProduct.Associator

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace HodgeAtoms

/-- If linear functionals take the coordinate values on the vectors, a vanishing
tensor sum forces every coefficient to vanish. -/
@[blueprint "residueCubicTensorCoeff"]
theorem residueCubicTensorCoeff {R : Type*} [CommSemiring R]
    {E : Type*} [Fintype E] [DecidableEq E]
    {K V : Type*} [AddCommMonoid K] [Module R K] [AddCommMonoid V] [Module R V]
    (c : E → K) (v : E → V)
    (φ : E → (V →ₗ[R] R)) (hφ : ∀ e d, φ e (v d) = if d = e then (1 : R) else 0)
    (h : (∑ d : E, (c d) ⊗ₜ[R] (v d) : K ⊗[R] V) = 0) : ∀ e, c e = 0 := by
  intro e
  let Ψ : (K ⊗[R] V) →ₗ[R] K :=
    (TensorProduct.rid R K).toLinearMap.comp
      (TensorProduct.map (LinearMap.id : K →ₗ[R] K) (φ e))
  have hΨ : ∀ (k : K) (w : V), Ψ (k ⊗ₜ[R] w) = (φ e w) • k := by
    intro k w
    rfl
  have h0 : Ψ (∑ d : E, (c d) ⊗ₜ[R] (v d)) = 0 := by
    rw [h]
    exact map_zero Ψ
  rw [map_sum] at h0
  have hterm : ∀ d : E, Ψ ((c d) ⊗ₜ[R] (v d)) = if d = e then c d else 0 := by
    intro d
    have hΨd : Ψ ((c d) ⊗ₜ[R] (v d)) = (φ e (v d)) • (c d) := hΨ _ _
    rw [hΨd, hφ e d]
    by_cases hde : d = e <;> simp [hde]
  have hsum : (∑ d : E, Ψ ((c d) ⊗ₜ[R] (v d))) = c e := by
    have h1 : Ψ ((c e) ⊗ₜ[R] (v e)) = c e := by
      rw [hterm e]
      simp
    have h2 : ∀ d ∈ (Finset.univ : Finset E), d ≠ e →
        Ψ ((c d) ⊗ₜ[R] (v d)) = 0 := by
      intro d _ hd
      rw [hterm d]
      simp [hd]
    rw [Finset.sum_eq_single e h2]
    · exact h1
    · intro hcontra
      simp at hcontra
  rw [hsum] at h0
  exact h0

end HodgeAtoms
