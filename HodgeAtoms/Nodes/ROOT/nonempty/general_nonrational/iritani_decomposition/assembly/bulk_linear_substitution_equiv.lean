module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.cone_bulk_substitution_public.bulkLinearSubstitution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.cone_bulk_substitution.api.bulk_linear_substitution_apply_of_mem
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.cone_bulk_substitution.api.bulk_linear_substitution_apply_of_not_mem

public section

namespace HodgeAtoms

/-- The row-by-row composition identity for two linear substitutions of bulk coordinates. -/
theorem sum_smul_bulkLinearSubstitution_apply_of_mem
    {R T : Type*} [Semiring R] [AddCommMonoid T] [Module R T] {L : ℕ}
    (b : {k : ℕ // 0 < k} → T) (j : Fin (L + 1) → {k : ℕ // 0 < k})
    (hj : Function.Injective j)
    (M N : Matrix (Fin (L + 1)) (Fin (L + 1)) R)
    (hMN : M * N = 1) (γ : Fin (L + 1)) :
    (∑ α, M γ α • bulkLinearSubstitution b j N (j α)) = b (j γ) := by
  have hsum : ∀ α, bulkLinearSubstitution b j N (j α) = ∑ δ, N α δ • b (j δ) :=
    fun α => bulkLinearSubstitution_apply_of_mem b j N hj α
  simp_rw [hsum]
  calc
    (∑ α, M γ α • ∑ δ, N α δ • b (j δ))
        = ∑ α, ∑ δ, (M γ α * N α δ) • b (j δ) := by
          apply Finset.sum_congr rfl
          intro α _
          rw [Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro δ _
          rw [smul_smul]
    _ = ∑ δ, (∑ α, M γ α * N α δ) • b (j δ) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro δ _
          rw [Finset.sum_smul]
    _ = ∑ δ, (if γ = δ then (1 : R) else 0) • b (j δ) := by
          apply Finset.sum_congr rfl
          intro δ _
          rw [← Matrix.mul_apply, hMN, Matrix.one_apply]
    _ = b (j γ) := by simp

/-- A degree-preserving invertible linear substitution of finitely many bulk coordinates is
realized by a continuous algebra automorphism of the completed Laurent cone-and-bulk algebra,
both on the substitution and on its inverse. -/
theorem exists_bulkLinearSubstitution_algEquiv
    {T : Type} [Ring T] [Algebra ℂ T] [TopologicalSpace T]
    {C : Type} [AddCommMonoid C] {d : {k : ℕ // 0 < k} → ℕ}
    {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    (ops : LaurentConeBulkOperators T C d z a Q b) {L : ℕ}
    (j : Fin (L + 1) → {k : ℕ // 0 < k}) (hj : Function.Injective j)
    (M M_inv : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ)
    (hM : ∀ β α, M β α ≠ 0 → d (j β) = d (j α))
    (hMinv : ∀ β α, M_inv β α ≠ 0 → d (j β) = d (j α))
    (hMM : M * M_inv = 1) (hMinvM : M_inv * M = 1) :
    ∃ θ : T ≃ₐ[ℂ] T,
      Continuous (θ : T → T) ∧ Continuous (θ.symm : T → T) ∧
      IsBulkFreeSubstitution ops θ.toAlgHom (bulkLinearSubstitution b j M) ∧
      IsBulkFreeSubstitution ops θ.symm.toAlgHom (bulkLinearSubstitution b j M_inv) := by
  obtain ⟨σ, hσ⟩ := isBulkFreeSubstitution_linear_exists ops j hj M hM
  obtain ⟨τ, hτ⟩ := isBulkFreeSubstitution_linear_exists ops j hj M_inv hMinv
  have hid : IsBulkFreeSubstitution ops (AlgHom.id ℂ T) b := by
    refine ⟨⟨continuous_id, rfl, rfl, fun _ => rfl, fun _ => rfl⟩, ?_⟩
    intro x _
    rfl
  have hcomp1 : IsBulkFreeSubstitution ops (τ.comp σ) b := by
    refine ⟨⟨hτ.1.1.comp hσ.1.1, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [AlgHom.comp_apply, hσ.1.2.1, hτ.1.2.1]
    · rw [AlgHom.comp_apply, hσ.1.2.2.1, hτ.1.2.2.1]
    · intro c
      rw [AlgHom.comp_apply, hσ.1.2.2.2.1, hτ.1.2.2.2.1]
    · intro k
      change τ (σ (b k)) = b k
      rw [hσ.1.2.2.2.2 k]
      by_cases hk : ∃ γ, j γ = k
      · obtain ⟨γ, hγ⟩ := hk
        rw [← hγ, bulkLinearSubstitution_apply_of_mem b j M hj γ]
        simp only [map_sum, map_smul, hτ.1.2.2.2.2]
        exact sum_smul_bulkLinearSubstitution_apply_of_mem b j hj M M_inv hMM γ
      · rw [bulkLinearSubstitution_apply_of_not_mem b j M k hk, hτ.1.2.2.2.2 k,
          bulkLinearSubstitution_apply_of_not_mem b j M_inv k hk]
    · intro x hx
      change τ (σ x) = x
      rw [hσ.2 x hx, hτ.2 x hx]
  have hcomp2 : IsBulkFreeSubstitution ops (σ.comp τ) b := by
    refine ⟨⟨hσ.1.1.comp hτ.1.1, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [AlgHom.comp_apply, hτ.1.2.1, hσ.1.2.1]
    · rw [AlgHom.comp_apply, hτ.1.2.2.1, hσ.1.2.2.1]
    · intro c
      rw [AlgHom.comp_apply, hτ.1.2.2.2.1, hσ.1.2.2.2.1]
    · intro k
      change σ (τ (b k)) = b k
      rw [hτ.1.2.2.2.2 k]
      by_cases hk : ∃ γ, j γ = k
      · obtain ⟨γ, hγ⟩ := hk
        rw [← hγ, bulkLinearSubstitution_apply_of_mem b j M_inv hj γ]
        simp only [map_sum, map_smul, hσ.1.2.2.2.2]
        exact sum_smul_bulkLinearSubstitution_apply_of_mem b j hj M_inv M hMinvM γ
      · rw [bulkLinearSubstitution_apply_of_not_mem b j M_inv k hk, hσ.1.2.2.2.2 k,
          bulkLinearSubstitution_apply_of_not_mem b j M k hk]
    · intro x hx
      change σ (τ x) = x
      rw [hτ.2 x hx, hσ.2 x hx]
  have huniq1 : τ.comp σ = AlgHom.id ℂ T :=
    isBulkFreeSubstitution_unique ops hcomp1 hid
  have huniq2 : σ.comp τ = AlgHom.id ℂ T :=
    isBulkFreeSubstitution_unique ops hcomp2 hid
  let θ : T ≃ₐ[ℂ] T := AlgEquiv.ofAlgHom σ τ huniq2 huniq1
  refine ⟨θ, ?_, ?_, ?_, ?_⟩
  · have hθ : (θ : T → T) = σ := funext fun x => AlgEquiv.ofAlgHom_apply σ τ huniq2 huniq1 x
    rw [hθ]
    exact hσ.1.1
  · have hθ : (θ.symm : T → T) = τ := by
      funext x
      exact AlgEquiv.ofAlgHom_symm_apply σ τ huniq2 huniq1 x
    rw [hθ]
    exact hτ.1.1
  · have hθ : θ.toAlgHom = σ := AlgHom.ext fun x => AlgEquiv.ofAlgHom_apply σ τ huniq2 huniq1 x
    rw [hθ]
    exact hσ
  · have hθ : θ.symm.toAlgHom = τ := by
      apply AlgHom.ext
      intro x
      exact AlgEquiv.ofAlgHom_symm_apply σ τ huniq2 huniq1 x
    rw [hθ]
    exact hτ

end HodgeAtoms
