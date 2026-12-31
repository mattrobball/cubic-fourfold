module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.Analysis.Complex.Basic

public section
open scoped TensorProduct

namespace HodgeAtoms

/-- Intertwining for each term of the Euler combination implies intertwining
for their weighted difference, with coefficients acting from the left. -/
theorem finiteSlice_z_columns
    {A H V K L J : Type*} [Ring A] [Algebra ℂ A]
    [AddCommGroup H] [Module ℂ H] [AddCommGroup V] [Module ℂ V]
    [Fintype K] [Fintype L] [Fintype J]
    (b : Module.Basis K ℂ H) (v : L → V) (ψ : L → K → A)
    (B : J → H ⊗[ℂ] A → H ⊗[ℂ] A) (C : J → V ⊗[ℂ] A → V ⊗[ℂ] A)
    (D : H ⊗[ℂ] A → H ⊗[ℂ] A) (E : V ⊗[ℂ] A → V ⊗[ℂ] A)
    (w : J → A) (a : A) :
    let S (s : K → A) := ∑ k, b k ⊗ₜ[ℂ] s k
    let F (s : K → A) := ∑ i, v i ⊗ₜ[ℂ] ∑ k, s k * ψ i k
    let M (x : A) := LinearMap.lTensor H (LinearMap.mulLeft ℂ x)
    let N (x : A) := LinearMap.lTensor V (LinearMap.mulLeft ℂ x)
    (∀ j s t, B j (S s) = S t → C j (F s) = F t) →
    (∀ s t, D (S s) = S t → E (F s) = F t) →
    ∀ s, ∃ t, M a (S s) - D (S s) - ∑ j, M (w j) (B j (S s)) = S t ∧
      N a (F s) - E (F s) - ∑ j, N (w j) (C j (F s)) = F t := by
  intro S F M N hB hD s
  let β := Algebra.TensorProduct.basis A b
  let e := TensorProduct.comm ℂ H A
  have hS : Function.Surjective S := by
    intro x
    refine ⟨fun k => β.repr (e x) k, e.injective ?_⟩
    have h := β.sum_repr (e x)
    simp only [β, Algebra.TensorProduct.basis_apply, TensorProduct.smul_tmul', smul_eq_mul,
      mul_one] at h
    simpa only [S, e, β, map_sum, TensorProduct.comm_tmul] using h
  obtain ⟨u,hu⟩ := hS (D (S s))
  choose r hr using fun j => hS (B j (S s))
  refine ⟨fun k => a * s k - u k - ∑ j, w j * r j k, ?_, ?_⟩
  · simp only [← hu, ← hr, S, M, map_sum, LinearMap.lTensor_tmul, LinearMap.mulLeft_apply,
      TensorProduct.tmul_sub, TensorProduct.tmul_sum, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (s := Finset.univ (α := J))]
  · have he := hD s u hu.symm
    have hc (j) := hB j s (r j) (hr j).symm
    simp only [he, hc]
    simp only [F, N, map_sum, LinearMap.lTensor_tmul, LinearMap.mulLeft_apply,
      sub_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc, Finset.sum_sub_distrib,
      TensorProduct.tmul_sub, TensorProduct.tmul_sum]
    rw [Finset.sum_comm (s := Finset.univ (α := J))]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]

end HodgeAtoms
