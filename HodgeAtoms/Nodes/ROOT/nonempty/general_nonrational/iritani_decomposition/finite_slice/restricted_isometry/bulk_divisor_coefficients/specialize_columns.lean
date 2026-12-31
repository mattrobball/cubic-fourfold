module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.Analysis.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.column_extension

public section
open scoped TensorProduct

namespace HodgeAtoms

/-- A finite combination of transported sections has the corresponding
left-weighted coordinates in the original state space basis. -/
theorem finiteSlice_weighted_coordinates
    {A B V K J : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    [AddCommGroup V] [Module ℂ V] [Fintype K]
    (σ : A →ₐ[ℂ] B) (S : Finset J) (w : J → B) (v : K → V)
    (r : K → A) (s : J → K → A) :
    σ.toLinearMap.rTensor V (∑ k, r k ⊗ₜ[ℂ] v k) +
      ∑ j ∈ S, w j • σ.toLinearMap.rTensor V (∑ k, s j k ⊗ₜ[ℂ] v k) =
    TensorProduct.comm ℂ V B
      (∑ k, v k ⊗ₜ[ℂ] (σ (r k) + ∑ j ∈ S, w j * σ (s j k))) := by
  simp only [map_sum, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
    TensorProduct.comm_tmul, Finset.smul_sum, TensorProduct.smul_tmul', smul_eq_mul,
    TensorProduct.add_tmul, TensorProduct.sum_tmul, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := S)]

/-- A finite chain rule on the source and image columns descends master
connection identities to all sections of the specialized matrix block. -/
theorem finiteSlice_intertwining_of_finite_chain
    {A B H V K L J : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    [AddCommGroup H] [Module ℂ H] [AddCommGroup V] [Module ℂ V]
    [Fintype K] [Fintype L]
    (σ : A →ₐ[ℂ] B) (S : Finset J) (w : J → B)
    (b : Module.Basis K ℂ H) (v : L → V) (ψ : L → K → A)
    (D P : B → B)
    (T : (H ⊗[ℂ] B) →+ (H ⊗[ℂ] B)) (U : (V ⊗[ℂ] B) →+ (V ⊗[ℂ] B))
    (t₀ : K → A ⊗[ℂ] H) (t₁ : K → J → A ⊗[ℂ] H)
    (u₀ : K → A ⊗[ℂ] V) (u₁ : K → J → A ⊗[ℂ] V) :
    let e := TensorProduct.comm ℂ H B
    let f := TensorProduct.comm ℂ V B
    let src (s : K → A) := ∑ k, s k ⊗ₜ[ℂ] b k
    let tgt (s : K → A) := ∑ i, (∑ k, s k * ψ i k) ⊗ₜ[ℂ] v i
    let image (s : K → B) := ∑ i, v i ⊗ₜ[ℂ] ∑ k, s k * σ (ψ i k)
    (∀ a x, e (T (e.symm (a • e x))) = D a • e x + P a • e (T x)) →
    (∀ a y, f (U (f.symm (a • f y))) = D a • f y + P a • f (U y)) →
    (∀ k, ∃ r, t₀ k = src r ∧ u₀ k = tgt r) →
    (∀ k j, ∃ s, t₁ k j = src s ∧ u₁ k j = tgt s) →
    (∀ k, e (T (b k ⊗ₜ[ℂ] (1 : B))) = σ.toLinearMap.rTensor H (t₀ k) +
      ∑ j ∈ S, w j • σ.toLinearMap.rTensor H (t₁ k j)) →
    (∀ k, f (U (∑ i, v i ⊗ₜ[ℂ] σ (ψ i k))) = σ.toLinearMap.rTensor V (u₀ k) +
      ∑ j ∈ S, w j • σ.toLinearMap.rTensor V (u₁ k j)) →
    ∀ s t : K → B, T (∑ k, b k ⊗ₜ[ℂ] s k) = ∑ k, b k ⊗ₜ[ℂ] t k →
      U (image s) = image t := by
  intro e f src tgt image hT hU h₀ h₁ ht hu
  refine finiteSlice_intertwining_of_columns b v (fun i k => σ (ψ i k)) D P T U hT hU ?_
  intro k
  obtain ⟨r, hr, hr'⟩ := h₀ k
  choose s hs hs' using h₁ k
  refine ⟨fun i => σ (r i) + ∑ j ∈ S, w j * σ (s j i), ?_, ?_⟩
  · apply e.injective
    rw [ht, hr]
    simp only [hs]
    exact finiteSlice_weighted_coordinates σ S w (⇑b) r s
  · apply f.injective
    rw [hu, hr']
    simp only [hs']
    refine (finiteSlice_weighted_coordinates σ S w v
      (fun i => ∑ l, r l * ψ i l) (fun j i => ∑ l, s j l * ψ i l)).trans ?_
    apply congrArg f
    refine Finset.sum_congr rfl fun i _ => ?_
    apply congrArg (fun a => v i ⊗ₜ[ℂ] a)
    simp only [map_sum, map_mul, Finset.mul_sum, add_mul, Finset.sum_mul,
      Finset.sum_add_distrib, mul_assoc]
    rw [Finset.sum_comm (s := S)]

end HodgeAtoms
