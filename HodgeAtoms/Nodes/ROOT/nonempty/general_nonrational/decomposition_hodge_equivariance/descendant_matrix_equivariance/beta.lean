module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.cone_bulk_substitution_public.bulkLinearSubstitution
public import Mathlib.Data.Matrix.Mul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.cone_bulk_substitution.api.bulk_linear_substitution_apply_of_mem
import Mathlib.Algebra.Module.BigOperators

public section

namespace HodgeAtoms

/-- An intertwining matrix transports the substituted distinguished generators
to the induced action on their finite linear combinations. -/
theorem IsBulkFreeSubstitution.reconstructed_generators
    {T : Type} [Ring T] [Algebra ℂ T] [TopologicalSpace T]
    {C : Type} [AddCommMonoid C] {d : {k : ℕ // 0 < k} → ℕ}
    {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    {ops : LaurentConeBulkOperators T C d z a Q b}
    {K : Type} [Fintype K] {L : ℕ} {j : Fin (L + 1) → {k : ℕ // 0 < k}}
    {M : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ} {σ : T →ₐ[ℂ] T}
    (hσ : IsBulkFreeSubstitution ops σ (bulkLinearSubstitution b j M))
    (hj : Function.Injective j) (B : Matrix K (Fin (L + 1)) ℂ) (U : Matrix K K ℂ)
    (hb : B * M = U * B) :
    let β (i : K) := ∑ α, B i α • b (j α)
    ∀ i, σ (β i) = ∑ k, U i k • β k := by
  intro β i
  have hs (α : Fin (L + 1)) : σ (b (j α)) = ∑ δ, M α δ • b (j δ) :=
    (hσ.1.2.2.2.2 (j α)).trans (bulkLinearSubstitution_apply_of_mem b j M hj α)
  simp only [β, map_sum, map_smul, hs, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset K))]
  simp only [← Finset.sum_smul, ← Matrix.mul_apply, hb]

end HodgeAtoms
