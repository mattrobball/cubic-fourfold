module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Sort

public section
namespace HodgeAtoms

/-- The marks of the glued curve in the boundary term of a set `I` of tail marks: the first piece
carries the mark `0` and the tail marks in `I`, and is glued at its last mark; the second piece
carries the marks `1`, `2` and the other tail marks, and is glued at its first mark. -/
theorem trrMarks_exists {s : ℕ} (I : Finset (Fin s)) :
    let leftLabel : Fin (I.card + 1) → Fin (s + 3) :=
      Fin.cons 0 (fun t => (I.orderEmbOfFin rfl t).succ.succ.succ)
    let rightLabel : Fin (Iᶜ.card + 2) → Fin (s + 3) :=
      Fin.cons 1 (Fin.cons 2 (fun t => (Iᶜ.orderEmbOfFin rfl t).succ.succ.succ))
    ∃ e : OneNodeMarks (Fin.last (I.card + 1)) (0 : Fin (Iᶜ.card + 3)) ≃ Fin (s + 3),
      (∀ t : Fin (I.card + 1),
        e (.inl ⟨t.castSucc, (Fin.castSucc_lt_last t).ne⟩) = leftLabel t) ∧
      ∀ t : Fin (Iᶜ.card + 2), e (.inr ⟨t.succ, Fin.succ_ne_zero t⟩) = rightLabel t := by
  intro leftLabel rightLabel
  let F : OneNodeMarks (Fin.last (I.card + 1)) (0 : Fin (Iᶜ.card + 3)) → Fin (s + 3) :=
    Sum.elim (fun t => leftLabel (t.1.castPred t.2)) (fun t => rightLabel (t.1.pred t.2))
  have hl (t : Fin (I.card + 1)) :
      F (.inl ⟨t.castSucc, (Fin.castSucc_lt_last t).ne⟩) = leftLabel t :=
    congrArg leftLabel (Fin.castPred_castSucc)
  have hr (t : Fin (Iᶜ.card + 2)) : F (.inr ⟨t.succ, Fin.succ_ne_zero t⟩) = rightLabel t :=
    congrArg rightLabel (Fin.pred_succ t)
  have surj : Function.Surjective F := by
    intro r
    induction r using Fin.cases with
    | zero => exact ⟨_, hl 0⟩
    | succ r =>
      induction r using Fin.cases with
      | zero => exact ⟨_, hr 0⟩
      | succ r =>
        induction r using Fin.cases with
        | zero => exact ⟨_, hr 1⟩
        | succ r =>
          by_cases h : r ∈ I
          · obtain ⟨t, ht⟩ : r ∈ Set.range (I.orderEmbOfFin rfl) := by
              rw [Finset.range_orderEmbOfFin]; exact h
            refine ⟨_, (hl t.succ).trans ?_⟩
            exact congrArg (fun a : Fin s => a.succ.succ.succ) ht
          · obtain ⟨t, ht⟩ : r ∈ Set.range (Iᶜ.orderEmbOfFin rfl) := by
              rw [Finset.range_orderEmbOfFin]; simpa using h
            refine ⟨_, (hr t.succ.succ).trans ?_⟩
            exact congrArg (fun a : Fin s => a.succ.succ.succ) ht
  have card : Fintype.card (OneNodeMarks (Fin.last (I.card + 1)) (0 : Fin (Iᶜ.card + 3))) =
      Fintype.card (Fin (s + 3)) := by
    have h := Finset.card_add_card_compl I
    rw [Fintype.card_fin] at h
    rw [Fintype.card_sum, Fintype.card_subtype_compl, Fintype.card_subtype_compl]
    simp only [Fintype.card_fin, Fintype.card_unique]
    omega
  let e := Equiv.ofBijective F ((Fintype.bijective_iff_surjective_and_card F).2 ⟨surj, card⟩)
  exact ⟨e, hl, hr⟩

/-- Values listed on the marks of the glued curve restrict to the values on the two pieces. -/
theorem trrMarks_value {A : Type*} {s : ℕ} (I : Finset (Fin s)) (f : Fin (I.card + 2) → A)
    (g : Fin (Iᶜ.card + 3) → A) :
    let leftLabel : Fin (I.card + 1) → Fin (s + 3) :=
      Fin.cons 0 (fun t => (I.orderEmbOfFin rfl t).succ.succ.succ)
    let rightLabel : Fin (Iᶜ.card + 2) → Fin (s + 3) :=
      Fin.cons 1 (Fin.cons 2 (fun t => (Iᶜ.orderEmbOfFin rfl t).succ.succ.succ))
    ∀ tail : Fin s → A,
      (∀ (t : Fin s) (h : t ∈ I), tail t = f ((I.orderIsoOfFin rfl).symm ⟨t, h⟩).succ.castSucc) →
      (∀ (t : Fin s) (h : t ∉ I), tail t =
        g ((Iᶜ.orderIsoOfFin rfl).symm ⟨t, Finset.mem_compl.mpr h⟩).succ.succ.succ) →
      let q : Fin (s + 3) → A := Fin.cons (f 0) (Fin.cons (g 1) (Fin.cons (g 2) tail))
      (∀ t, q (leftLabel t) = f t.castSucc) ∧ ∀ t, q (rightLabel t) = g t.succ := by
  intro leftLabel rightLabel tail hf hg q
  constructor
  · intro t
    induction t using Fin.cases with
    | zero => rfl
    | succ t =>
      refine (hf _ (Finset.orderEmbOfFin_mem I rfl t)).trans (congrArg (fun a => f a) ?_)
      exact congrArg (fun a : Fin I.card => a.succ.castSucc)
        ((I.orderIsoOfFin rfl).symm_apply_apply t)
  · intro t
    induction t using Fin.cases with
    | zero => rfl
    | succ t =>
      induction t using Fin.cases with
      | zero => rfl
      | succ t =>
        refine (hg _ (Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Iᶜ rfl t))).trans
          (congrArg (fun a => g a) ?_)
        exact congrArg (fun a : Fin Iᶜ.card => a.succ.succ.succ)
          ((Iᶜ.orderIsoOfFin rfl).symm_apply_apply t)

end HodgeAtoms
