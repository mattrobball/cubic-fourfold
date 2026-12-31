module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.twisted_cone_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion.api
import HodgeAtoms.Nodes.Concepts.NonnegativeZCoefficientSubring.api
import Mathlib.LinearAlgebra.TensorProduct.Basis
public section
namespace HodgeAtoms
open QRR

open scoped TensorProduct


/-- For any compatible sequence of Euler loop stages with stage zero equal to z times the unit, the nonnegative part of the sequence minus z gives compatible positive stages with zero initial stage. -/
theorem eulerLoop_positive_input
    {Γ J H : Type} [AddCommMonoid Γ] [LinearOrder J] [Ring H] [Algebra ℂ H]
    (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
    (f : ∀ n, EulerLoopStage ω degx pos H n)
    (hf : ∀ n, eulerLoopTransition ω degx pos H n (f (n+1)) = f n)
    (h0 : f 0 = (HahnSeries.single 1 1 : LaurentSeries (EulerStage ω degx pos 0)) ⊗ₜ[ℂ] (1 : H)) :
    ∃ τ : ∀ n, EulerLoopStage ω degx pos H n,
      (∀ n, eulerLoopTransition ω degx pos H n (τ (n+1)) = τ n) ∧
      (∀ n, τ n ∈ eulerLoopStagePositive ω degx pos H n) ∧ τ 0 = 0 ∧
      (∀ (n : ℕ) (k : ℤ), eulerLoopCoeff ω degx pos H n k (τ n) =
        if 0 ≤ k then eulerLoopCoeff ω degx pos H n k
          (f n - (HahnSeries.single 1 1 : LaurentSeries (EulerStage ω degx pos n)) ⊗ₜ[ℂ] (1 : H))
        else 0) := by
  classical
  let T : ∀ n : ℕ, LaurentSeries (EulerStage ω degx pos n) →ₗ[ℂ]
      LaurentSeries (EulerStage ω degx pos n) :=
    fun _ => LinearMap.id - HahnSeries.truncLTLinearMap ℂ (0 : ℤ)
  let P : ∀ n : ℕ, EulerLoopStage ω degx pos H n →ₗ[ℂ] EulerLoopStage ω degx pos H n :=
    fun n => (T n).rTensor H
  let z : ∀ n : ℕ, EulerLoopStage ω degx pos H n :=
    fun n => (HahnSeries.single 1 1 : LaurentSeries (EulerStage ω degx pos n)) ⊗ₜ[ℂ] (1 : H)
  let τ : ∀ n : ℕ, EulerLoopStage ω degx pos H n := fun n => P n (f n - z n)
  have hTcoeff : ∀ (n : ℕ) (s : LaurentSeries (EulerStage ω degx pos n)) (k : ℤ),
      (T n s).coeff k = if 0 ≤ k then s.coeff k else 0 := by
    intro n s k
    dsimp only [T]
    rw [LinearMap.sub_apply, LinearMap.id_apply]
    change (s - HahnSeries.truncLT (0 : ℤ) s).coeff k = if 0 ≤ k then s.coeff k else 0
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_truncLT]
    by_cases hk : 0 ≤ k
    · have hlt : ¬ k < (0 : ℤ) := by omega
      rw [ite_eq_right hlt, ite_eq_left hk, sub_zero]
    · have hlt : k < (0 : ℤ) := by omega
      rw [ite_eq_left hlt, ite_eq_right hk, sub_self]
  have hcoeff : ∀ (n : ℕ) (x : EulerLoopStage ω degx pos H n) (k : ℤ),
      eulerLoopCoeff ω degx pos H n k (P n x) =
        if 0 ≤ k then eulerLoopCoeff ω degx pos H n k x else 0 := by
    intro n x k
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb =>
        rw [map_add (P n), map_add (eulerLoopCoeff ω degx pos H n k), ha, hb]
        split_ifs <;> simp
    | tmul s h =>
        dsimp only [P]
        rw [LinearMap.rTensor_tmul]
        rw [eulerLoopCoeff_def, LinearMap.rTensor_tmul]
        change ((T n s).coeff k) ⊗ₜ[ℂ] h =
          (if 0 ≤ k then s.coeff k ⊗ₜ[ℂ] h else 0)
        rw [hTcoeff n s k]
        split_ifs <;> simp [TensorProduct.zero_tmul]
  have hpos : ∀ (n : ℕ) (x : EulerLoopStage ω degx pos H n),
      P n x ∈ eulerLoopStagePositive ω degx pos H n := by
    intro n x
    rw [eulerLoopStagePositive_def]
    induction x using TensorProduct.induction_on with
    | zero =>
        rw [map_zero (P n)]
        exact Submodule.zero_mem _
    | add a b ha hb =>
        rw [map_add (P n) a b]
        exact Submodule.add_mem _ ha hb
    | tmul s h =>
        dsimp only [P]
        rw [LinearMap.rTensor_tmul]
        refine Submodule.subset_span ?_
        refine ⟨h, T n s, ?_, rfl⟩
        rw [Nodes.Concepts.mem_nonnegativeZCoefficientSubring_iff]
        intro k hk
        rw [hTcoeff n s k]
        rw [ite_eq_right (by omega : ¬ (0 : ℤ) ≤ k)]
  have hz : ∀ n : ℕ, eulerLoopTransition ω degx pos H n (z (n+1)) = z n := by
    intro n
    dsimp only [z]
    rw [eulerLoopTransition_def, TensorProduct.map_tmul, LinearMap.id_apply]
    congr 1
    rw [eulerLaurentTransition_apply]
    rw [← HahnSeries.mapAlgHom_apply (eulerStageTransition ω degx pos n)
      (HahnSeries.single (1 : ℤ) (1 : EulerStage ω degx pos (n+1)))]
    rw [HahnSeries.mapAlgHom_single]
    simp
  have hTtrans : ∀ (n : ℕ) (s : LaurentSeries (EulerStage ω degx pos (n+1))),
      eulerLaurentTransition ω degx pos n (T (n+1) s) =
        T n (eulerLaurentTransition ω degx pos n s) := by
    intro n s
    apply HahnSeries.ext
    funext k
    rw [eulerLaurentTransition_apply, HahnSeries.map_coeff]
    rw [hTcoeff (n+1) s k]
    rw [hTcoeff n (eulerLaurentTransition ω degx pos n s) k]
    rw [eulerLaurentTransition_apply, HahnSeries.map_coeff]
    split_ifs with hk <;> simp
  have hcomm : ∀ (n : ℕ) (x : EulerLoopStage ω degx pos H (n+1)),
      eulerLoopTransition ω degx pos H n (P (n+1) x) =
        P n (eulerLoopTransition ω degx pos H n x) := by
    intro n x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb =>
        simp only [map_add, ha, hb]
    | tmul s h =>
        dsimp only [P]
        simp only [eulerLoopTransition_def, LinearMap.rTensor_tmul, TensorProduct.map_tmul,
          LinearMap.id_apply, hTtrans n s]
  refine ⟨τ, ?_, ?_, ?_, ?_⟩
  · intro n
    change eulerLoopTransition ω degx pos H n (P (n+1) (f (n+1) - z (n+1))) =
      P n (f n - z n)
    rw [hcomm n, map_sub, hf n, hz n]
  · intro n
    change P n (f n - z n) ∈ eulerLoopStagePositive ω degx pos H n
    exact hpos n (f n - z n)
  · change P 0 (f 0 - z 0) = 0
    change P 0 (f 0 - (HahnSeries.single 1 1 : LaurentSeries (EulerStage ω degx pos 0)) ⊗ₜ[ℂ] (1 : H)) = 0
    rw [← h0, sub_self, map_zero]
  · intro n k
    exact hcoeff n (f n - z n) k

end HodgeAtoms
