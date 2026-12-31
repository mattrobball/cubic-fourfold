module
public import Mathlib.Data.Finset.Sort

public section
namespace HodgeAtoms

/-- Enumerate the occupied slots in increasing order. The omitted slots are
exactly those of degree zero carrying a single input. -/
theorem bigJFixed_free_iff {m s : ℕ} {Γ : Type*} [Zero Γ] (σ : Fin m → Fin s) (d : Fin s → Γ) :
    ∃ n : ℕ, ∃ u : Fin n ↪ Fin s, ∀ i, i ∉ Set.range u ↔
      (Finset.univ.filter fun a => σ a = i).card = 1 ∧ d i = 0 := by
  classical
  let B := Finset.univ.filter fun i => ¬ ((Finset.univ.filter fun a => σ a = i).card = 1 ∧ d i = 0)
  refine ⟨B.card, (B.orderEmbOfFin rfl).toEmbedding, fun i => ?_⟩
  change i ∉ Set.range (B.orderEmbOfFin rfl) ↔ _
  rw [Finset.range_orderEmbOfFin]
  simp only [B, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, not_not]

end HodgeAtoms
