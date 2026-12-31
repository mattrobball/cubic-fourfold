module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued

public section
namespace HodgeAtoms
open Stack
open scoped Classical

/-- The prescribed numbering realizes any partition separating zero from one and two. -/
theorem separating_marks_of_set {s : ℕ}
    (e : ∀ I : Finset (Fin s), OneNodeMarks (Fin.last (I.card + 1)) (0 : Fin (Iᶜ.card + 3)) ≃ Fin (s + 3))
    (el : ∀ (I : Finset (Fin s)) (t : Fin (I.card + 1)),
      e I (.inl ⟨t.castSucc, (Fin.castSucc_lt_last t).ne⟩) =
        (Fin.cons 0 (fun t => (I.orderEmbOfFin rfl t).succ.succ.succ) : Fin (I.card + 1) → Fin (s + 3)) t)
    (er : ∀ (I : Finset (Fin s)) (t : Fin (Iᶜ.card + 2)),
      e I (.inr ⟨t.succ, Fin.succ_ne_zero t⟩) =
        (Fin.cons 1 (Fin.cons 2 (fun t => (Iᶜ.orderEmbOfFin rfl t).succ.succ.succ)) :
          Fin (Iᶜ.card + 2) → Fin (s + 3)) t)
    (J : Set (Fin (s+3))) (h0 : 0 ∈ J) (h1 : 1 ∉ J) (h2 : 2 ∉ J) :
    ∃ I : Finset (Fin s), (∀ t, e I (.inl t) ∈ J) ∧ ∀ t, e I (.inr t) ∉ J := by
  let I := Finset.univ.filter fun t : Fin s => t.succ.succ.succ ∈ J
  refine ⟨I, ?_, ?_⟩
  · rintro ⟨t, ht⟩
    induction t using Fin.lastCases with
    | last => exact (ht rfl).elim
    | cast t =>
      rw [el]
      cases t using Fin.cases with
      | zero => exact h0
      | succ t =>
        rw [Fin.cons_succ]
        exact (Finset.mem_filter.mp (I.orderEmbOfFin_mem rfl t)).2
  · rintro ⟨t, ht⟩
    cases t using Fin.cases with
    | zero => exact (ht rfl).elim
    | succ t =>
      rw [er]
      cases t using Fin.cases with
      | zero => exact h1
      | succ t =>
        rw [Fin.cons_succ]
        cases t using Fin.cases with
        | zero => exact h2
        | succ t =>
          rw [Fin.cons_succ]
          exact fun h => Finset.mem_compl.mp (Iᶜ.orderEmbOfFin_mem rfl t)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

end HodgeAtoms
