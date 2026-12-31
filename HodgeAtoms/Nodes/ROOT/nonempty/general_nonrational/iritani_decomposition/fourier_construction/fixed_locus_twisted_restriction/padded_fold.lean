module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_top_chern_cap_biprod
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle
public noncomputable section
open CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry HodgeAtoms.Stack
namespace HodgeAtoms

/-- Reordering summands and inserting zero bundles do not change the
carrier of an ordered direct sum. -/
theorem bigJFixed_padded_fold {Z : StackInGroupoids.{0}} {I : Type}
    (B : I → StackFiniteLocallyFreeModule Z) (l L : List I)
    (hl : l.Nodup) (hL : L.Nodup) (hs : l ⊆ L)
    (h0 : ∀ i ∉ l, IsZero (B i).carrier) :
    let F := fun s : List I => (s.map B).foldr stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_zero Z)
    Nonempty ((F L).carrier ≅ (F l).carrier) := by
  classical
  intro F
  have cons (i : I) (s : List I) :
      (F (i :: s)).carrier ≅ ((B i).carrier ⊞ (F s).carrier) :=
    biprodCarrierIso _ _
  have perm {s t : List I} (h : s.Perm t) : Nonempty ((F s).carrier ≅ (F t).carrier) := by
    induction h with
    | nil => exact ⟨Iso.refl _⟩
    | cons i _ ih => exact ⟨cons i _ ≪≫ biprod.mapIso (Iso.refl _) ih.some ≪≫ (cons i _).symm⟩
    | swap i j t =>
      exact ⟨cons j _ ≪≫ biprod.mapIso (Iso.refl _) (cons i t) ≪≫
        (biprod.associator _ _ _).symm ≪≫ biprod.mapIso (biprod.braiding _ _) (Iso.refl _) ≪≫
        biprod.associator _ _ _ ≪≫ biprod.mapIso (Iso.refl _) (cons j t).symm ≪≫ (cons i _).symm⟩
    | trans _ _ h k => exact ⟨h.some ≪≫ k.some⟩
  let keep := fun i => decide (i ∈ l)
  have drop (s : List I) : Nonempty ((F s).carrier ≅ (F (s.filter keep)).carrier) := by
    induction s with
    | nil => exact ⟨Iso.refl _⟩
    | cons i s ih =>
      by_cases hi : i ∈ l
      · rw [List.filter_cons_of_pos (show keep i = true by simp [keep,hi])]
        exact ⟨cons i _ ≪≫ biprod.mapIso (Iso.refl _) ih.some ≪≫ (cons i _).symm⟩
      · rw [List.filter_cons_of_neg (show ¬ keep i = true by simp [keep,hi])]
        have e : (B i).carrier ⊞ (F s).carrier ≅ (F s).carrier := by
          refine ⟨biprod.snd,biprod.inr,?_,biprod.inr_snd⟩
          apply biprod.hom_ext
          · exact (h0 i hi).eq_of_tgt _ _
          · simp
        exact ⟨cons i _ ≪≫ e ≪≫ ih.some⟩
  have hp : (L.filter keep).Perm l := by
    apply (List.perm_ext_iff_of_nodup (hL.filter _) hl).mpr
    intro i
    simp only [List.mem_filter, keep, decide_eq_true_eq]
    exact ⟨And.right,fun hi => ⟨hs hi,hi⟩⟩
  exact ⟨(drop L).some ≪≫ (perm hp).some⟩
end HodgeAtoms
