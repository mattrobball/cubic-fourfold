module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Sort

public section
namespace HodgeAtoms

/-- Order each part by the original marks, placing the output last on the second part. -/
theorem qrrFlowGRRBoundaryMarks {s : ℕ} (I : Finset (Fin s)) :
    let leftLabel : Fin I.card → Fin (s + 1) :=
    fun t => (I.orderEmbOfFin rfl t).castSucc
  let rightLabel : Fin (Iᶜ.card + 1) → Fin (s + 1) :=
    Fin.snoc (α := fun _ => Fin (s+1)) (fun t => (Iᶜ.orderEmbOfFin rfl t).castSucc) (Fin.last s)
  ∃ e : OneNodeMarks (Fin.last (I.card)) (0 : Fin (Iᶜ.card + 2)) ≃ Fin (s + 1),
      (∀ t : Fin I.card,
        e (.inl ⟨t.castSucc, (Fin.castSucc_lt_last t).ne⟩) = leftLabel t) ∧
      ∀ t : Fin (Iᶜ.card + 1), e (.inr ⟨t.succ, Fin.succ_ne_zero t⟩) = rightLabel t := by
  intro leftLabel rightLabel
  let F : OneNodeMarks (Fin.last (I.card)) (0 : Fin (Iᶜ.card + 2)) → Fin (s + 1) :=
    Sum.elim (fun t => leftLabel (t.1.castPred t.2)) (fun t => rightLabel (t.1.pred t.2))
  have hl (t : Fin I.card) :
      F (.inl ⟨t.castSucc, (Fin.castSucc_lt_last t).ne⟩) = leftLabel t :=
    congrArg leftLabel (Fin.castPred_castSucc)
  have hr (t : Fin (Iᶜ.card + 1)) : F (.inr ⟨t.succ, Fin.succ_ne_zero t⟩) = rightLabel t :=
    congrArg rightLabel (Fin.pred_succ t)
  have surj : Function.Surjective F := by
    intro r
    refine Fin.lastCases ?_ (fun r => ?_) r
    ·
      refine ⟨_, (hr (Fin.last _)).trans ?_⟩
      exact Fin.snoc_last ..
    ·
      by_cases h : r ∈ I
      · obtain ⟨t, ht⟩ : r ∈ Set.range (I.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]; exact h
        exact ⟨_, (hl t).trans (congrArg Fin.castSucc ht)⟩
      · obtain ⟨t, ht⟩ : r ∈ Set.range (Iᶜ.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]; simpa using h
        refine ⟨_, (hr t.castSucc).trans ?_⟩
        unfold rightLabel
        rw [Fin.snoc_castSucc, ht]
  have card : Fintype.card (OneNodeMarks (Fin.last (I.card)) (0 : Fin (Iᶜ.card + 2))) =
      Fintype.card (Fin (s + 1)) := by
    have h := Finset.card_add_card_compl I
    rw [Fintype.card_fin] at h
    rw [Fintype.card_sum, Fintype.card_subtype_compl, Fintype.card_subtype_compl]
    simp only [Fintype.card_fin, Fintype.card_unique]
    omega
  let e := Equiv.ofBijective F ((Fintype.bijective_iff_surjective_and_card F).2 ⟨surj, card⟩)
  exact ⟨e, hl, hr⟩

end HodgeAtoms
