module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.DirectSum.Module

@[expose] public section

namespace HodgeAtoms

/-- If `H_0` and `H_2` are spanned by nonzero vectors and every other `H_k` vanishes, those
two vectors form a basis of `⊕ H_k`, and so do they in the opposite order. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.graded_two_basis"]
theorem graded_two_basis {K : Type*} [Field K] (H : ℕ → Type*) [∀ k, AddCommGroup (H k)]
    [∀ k, Module K (H k)] (φ₀ : H 0) (φ₁ : H 2) (h0 : φ₀ ≠ 0) (h1 : φ₁ ≠ 0)
    (hs0 : ∀ x : H 0, ∃ c : K, c • φ₀ = x) (hs2 : ∀ x : H 2, ∃ c : K, c • φ₁ = x)
    (hz : ∀ k, k ≠ 0 → k ≠ 2 → Subsingleton (H k)) :
    ∃ b : Module.Basis (Fin 2) K (DirectSum ℕ H),
      b 0 = DirectSum.of H 0 φ₀ ∧ b 1 = DirectSum.of H 2 φ₁ ∧
      ∃ bdual : Module.Basis (Fin 2) K (DirectSum ℕ H),
        bdual 0 = DirectSum.of H 2 φ₁ ∧ bdual 1 = DirectSum.of H 0 φ₀ := by
  classical
  let v : Fin 2 → DirectSum ℕ H := ![DirectSum.lof K ℕ H 0 φ₀, DirectSum.lof K ℕ H 2 φ₁]
  have hli : LinearIndependent K v := by
    refine LinearIndependent.pair_iff.mpr fun s t hst => ?_
    have happ := fun k => congrArg (fun x : DirectSum ℕ H => x k) hst
    have hs := happ 0
    have ht := happ 2
    simp only [DirectSum.add_apply, DirectSum.smul_apply, DirectSum.lof_eq_of,
      DirectSum.of_eq_same, DirectSum.zero_apply] at hs ht
    rw [DirectSum.of_eq_of_ne _ _ _ (by norm_num : (0 : ℕ) ≠ 2), smul_zero, add_zero] at hs
    rw [DirectSum.of_eq_of_ne _ _ _ (by norm_num : (2 : ℕ) ≠ 0), smul_zero, zero_add] at ht
    exact ⟨(smul_eq_zero.mp hs).resolve_right h0, (smul_eq_zero.mp ht).resolve_right h1⟩
  have hsp : ⊤ ≤ Submodule.span K (Set.range v) := by
    rintro x -
    induction x using DirectSum.induction_on with
    | zero => exact Submodule.zero_mem _
    | of k a =>
      by_cases hk0 : k = 0
      · subst hk0
        obtain ⟨c, rfl⟩ := hs0 a
        rw [← DirectSum.lof_eq_of K, map_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
      · by_cases hk2 : k = 2
        · subst hk2
          obtain ⟨c, rfl⟩ := hs2 a
          rw [← DirectSum.lof_eq_of K, map_smul]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
        · have := hz k hk0 hk2
          rw [Subsingleton.elim a 0, map_zero]
          exact Submodule.zero_mem _
    | add x y hx hy => exact Submodule.add_mem _ hx hy
  let b := Module.Basis.mk hli hsp
  have hb0 : b 0 = DirectSum.of H 0 φ₀ := by simp [b, v, DirectSum.lof_eq_of]
  have hb1 : b 1 = DirectSum.of H 2 φ₁ := by simp [b, v, DirectSum.lof_eq_of]
  refine ⟨b, hb0, hb1, b.reindex (Equiv.swap 0 1), ?_, ?_⟩
  · simpa [Module.Basis.reindex_apply] using hb1
  · simpa [Module.Basis.reindex_apply] using hb0

end HodgeAtoms
