module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_unique
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.cone_bulk_substitution_public.bulkLinearSubstitution

@[expose] public section

namespace HodgeAtoms

/-- Restricting the parameter to the directions `S` after a linear substitution whose matrix fixes
those directions is the same as restricting directly: if `σ₀` is the bulk-free substitution
`b_(j α) ↦ 0` (`α ∉ S`), other `b_k` fixed, and `σ` the bulk-free substitution
`b_(j β) ↦ ∑_α M β α • b_(j α)` where the columns of `M` at `α ∈ S` are unit vectors, then
`σ₀ ∘ σ = σ₀`. -/
@[blueprint "ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.restriction_absorbs_substitution"]
theorem restriction_comp_linearSubstitution {T : Type} [Ring T] [Algebra ℂ T]
    [TopologicalSpace T] {C : Type} [AddCommMonoid C] {d : {k : ℕ // 0 < k} → ℕ}
    {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    (ops : LaurentConeBulkOperators T C d z a Q b) {L : ℕ}
    (j : Fin (L + 1) → {k : ℕ // 0 < k}) (hj : Function.Injective j)
    (S : Finset (Fin (L + 1))) (M : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ)
    (hM : ∀ α ∈ S, ∀ β, M β α = if β = α then 1 else 0)
    {σ₀ σ : T →ₐ[ℂ] T}
    (h₀ : IsBulkFreeSubstitution ops σ₀ (fun k => if ∃ α ∉ S, j α = k then 0 else b k))
    (h : IsBulkFreeSubstitution ops σ (bulkLinearSubstitution b j M)) :
    σ₀.comp σ = σ₀ := by
  classical
  obtain ⟨⟨hc₀, hz₀, ha₀, hQ₀, hb₀⟩, hfix₀⟩ := h₀
  obtain ⟨⟨hc, hz, ha, hQ, hb⟩, hfix⟩ := h
  -- the image of `b (j α)` under `σ₀`
  have hσ₀j : ∀ α, σ₀ (b (j α)) = if α ∈ S then b (j α) else 0 := by
    intro α
    rw [hb₀]
    by_cases hα : α ∈ S
    · have : ¬ ∃ α' ∉ S, j α' = j α := by
        rintro ⟨α', hα', he⟩
        exact hα' ((hj he) ▸ hα)
      simp [this, hα]
    · have : ∃ α' ∉ S, j α' = j α := ⟨α, hα, rfl⟩
      simp [this, hα]
  refine isBulkFreeSubstitution_unique ops ?_ ⟨⟨hc₀, hz₀, ha₀, hQ₀, hb₀⟩, hfix₀⟩
  refine ⟨⟨hc₀.comp hc, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [hz, hz₀]
  · simp [ha, ha₀]
  · intro c; simp [hQ, hQ₀]
  · intro k
    simp only [AlgHom.comp_apply, hb, bulkLinearSubstitution]
    by_cases hk : ∃ β, j β = k
    · obtain ⟨β, rfl⟩ := hk
      have hsum : (∑ β' : Fin (L + 1), if j β' = j β then ∑ α, M β' α • b (j α) else 0) =
          ∑ α, M β α • b (j α) := by
        rw [Finset.sum_eq_single β (fun β' _ hβ' => by simp [hj.ne hβ']) (by simp)]
        simp
      rw [if_pos ⟨β, rfl⟩, hsum, map_sum]
      simp only [map_smul, hσ₀j]
      rw [Finset.sum_eq_single β]
      · by_cases hβ : β ∈ S
        · have hββ := hM β hβ β
          simp only [if_pos rfl] at hββ
          have : ¬ ∃ α ∉ S, j α = j β := by
            rintro ⟨α, hα, he⟩
            exact hα ((hj he) ▸ hβ)
          simp [hββ, hβ, this]
        · have : ∃ α ∉ S, j α = j β := ⟨β, hβ, rfl⟩
          simp [hβ, this]
      · intro α _ hαβ
        by_cases hα : α ∈ S
        · rw [hM α hα β, if_neg (Ne.symm hαβ)]; simp
        · simp [hα]
      · simp
    · have hsum : (∑ β' : Fin (L + 1), if j β' = k then ∑ α, M β' α • b (j α) else 0) = 0 :=
        Finset.sum_eq_zero fun β' _ => if_neg fun h' => hk ⟨β', h'⟩
      rw [if_neg hk, hb₀]
  · intro x hx
    simp [hfix x hx, hfix₀ x hx]

end HodgeAtoms
