module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.loop_coordinates
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module_public.loopStagePositive
import HodgeAtoms.Nodes.Concepts.NonnegativeZCoefficientSubring.api

public section

open scoped TensorProduct BigOperators DirectSum

namespace HodgeAtoms.QRR

variable {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J] (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
  {H : Type} [Ring H] [Algebra ℂ H] {I : Type} [Fintype I] (φ : Module.Basis I ℂ H)

/-- An element of a stage of the loop module is given by the Laurent series of its coordinates. -/
theorem exists_loopCoord_series (n : ℕ) (t : LoopStage ω degx pos H n) :
    ∃ f : I → LaurentSeries (Stage ω degx pos n), t = ∑ a, f a ⊗ₜ[ℂ] φ a ∧
      ∀ k a, loopCoord ω degx pos φ n k a t = (f a).coeff k := by
  classical
  have h := (φ.baseChange (LaurentSeries (Stage ω degx pos n))).sum_repr t
  simp only [Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one] at h
  refine ⟨fun a => (φ.baseChange (LaurentSeries (Stage ω degx pos n))).repr t a, h.symm,
    fun k a => ?_⟩
  conv_lhs => rw [← h]
  rw [map_sum, Finset.sum_eq_single a]
  · rw [loopCoord_tmul, φ.repr_self, Finsupp.single_eq_same, one_smul]
  · intro b _ hb
    rw [loopCoord_tmul, φ.repr_self, Finsupp.single_eq_of_ne (Ne.symm hb), zero_smul]
  · exact fun h => absurd (Finset.mem_univ _) h

theorem mem_loopStagePositive_iff (n : ℕ) (t : LoopStage ω degx pos H n) :
    t ∈ loopStagePositive ω degx pos H n ↔
      ∀ k : ℤ, k < 0 → ∀ a, loopCoord ω degx pos φ n k a t = 0 := by
  constructor
  · intro ht k hk a
    rw [loopStagePositive] at ht
    induction ht using Submodule.span_induction with
    | mem t h =>
      obtain ⟨x, f, hf, rfl⟩ := h
      rw [loopCoord_tmul, Nodes.Concepts.mem_nonnegativeZCoefficientSubring_iff.mp hf k hk, smul_zero]
    | zero => exact map_zero _
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul c x _ hx => rw [map_smul, hx, smul_zero]
  · intro h
    obtain ⟨f, hf, hc⟩ := exists_loopCoord_series ω degx pos φ n t
    rw [hf, loopStagePositive]
    exact Submodule.sum_mem _ fun a _ => Submodule.subset_span ⟨φ a, f a,
      Nodes.Concepts.mem_nonnegativeZCoefficientSubring_iff.mpr fun k hk => by rw [← hc, h k hk a],
      rfl⟩

/-- The part of an element of a stage without negative powers of `z`. -/
theorem exists_nonneg_part (n : ℕ) (t : LoopStage ω degx pos H n) :
    ∃ s : LoopStage ω degx pos H n, ∀ k a, loopCoord ω degx pos φ n k a s =
      if 0 ≤ k then loopCoord ω degx pos φ n k a t else 0 := by
  classical
  obtain ⟨f, hf, hc⟩ := exists_loopCoord_series ω degx pos φ n t
  refine ⟨∑ a, (f a - HahnSeries.truncLT 0 (f a)) ⊗ₜ[ℂ] φ a, fun k a => ?_⟩
  rw [map_sum, Finset.sum_eq_single a]
  · rw [loopCoord_tmul, φ.repr_self, Finsupp.single_eq_same, one_smul, HahnSeries.coeff_sub,
      HahnSeries.coeff_truncLT, hc]
    by_cases hk : 0 ≤ k
    · rw [ite_eq_left hk, ite_eq_right (not_lt.mpr hk), sub_zero]
    · rw [ite_eq_right hk, ite_eq_left (not_le.mp hk), sub_self]
  · intro b _ hb
    rw [loopCoord_tmul, φ.repr_self, Finsupp.single_eq_of_ne (Ne.symm hb), zero_smul]
  · exact fun h => absurd (Finset.mem_univ _) h

end HodgeAtoms.QRR
