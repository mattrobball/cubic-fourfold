module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.CategoryTheory.Sites.QuasiCompact.ModuleFilteredColimitSections

public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms

universe w

/-- A section of a coproduct on a quasi-compact object is fixed by every sufficiently
large finite partial sum of the coordinate projectors. -/
theorem finiteSupport_of_quasiCompact_section {C : Type*} [Category* C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
    {I : Type*} [DecidableEq I] (F : I → SheafOfModules.{w} R) [HasCoproduct F]
    (W : C) (hW : Stacks.CategoryTheory.GrothendieckTopology.IsQuasiCompactObject J W)
    (y : (∐ F).val.obj (op W)) :
    ∃ s : Finset I, ∀ t : Finset I, s ⊆ t →
      (∑ i ∈ t, Sigma.π F i ≫ Sigma.ι F i).val.app (op W) y = y := by
  let G := SheafOfModules.toSheaf.{w} R ⋙ (sheafSections J AddCommGrpCat.{w}).obj (op W)
  have : PreservesColimitsOfShape (Discrete I) G :=
    Stacks.Sites.sheafOfModules_sections_preserves_coproducts J R W hW I
  have hcol : IsColimit (G.mapCocone (Cofan.mk (∐ F) (Sigma.ι F))) :=
    isColimitOfPreserves G (coproductIsCoproduct F)
  let e := fun t : Finset I => ∑ i ∈ t, Sigma.π F i ≫ Sigma.ι F i
  let H : AddSubgroup ((∐ F).val.obj (op W)) := {
    carrier := {x | ∃ s : Finset I, ∀ t : Finset I, s ⊆ t → (e t).val.app (op W) x = x}
    zero_mem' := ⟨∅,fun _ _ => map_zero _⟩
    add_mem' := by
      rintro x z ⟨s,hs⟩ ⟨u,hu⟩
      exact ⟨s ∪ u,fun t ht => by rw [map_add, hs t (Finset.union_subset_iff.mp ht).1,
        hu t (Finset.union_subset_iff.mp ht).2]⟩
    neg_mem' := by
      rintro x ⟨s,hs⟩
      exact ⟨s,fun t ht => by rw [map_neg, hs t ht]⟩ }
  let Q := AddCommGrpCat.of (ToType ((∐ F).val.obj (op W)) ⧸ H)
  let q : G.obj (∐ F) ⟶ Q := AddCommGrpCat.ofHom (QuotientAddGroup.mk' H)
  have hq : q = 0 := by
    refine hcol.hom_ext fun i => ?_
    ext x
    apply (QuotientAddGroup.eq_zero_iff _).2
    refine ⟨{i.as}, fun t ht => ?_⟩
    have h : Sigma.ι F i.as ≫ e t = Sigma.ι F i.as := by
      unfold e
      rw [Preadditive.comp_sum, Finset.sum_eq_single_of_mem i.as (ht (by simp))]
      · simp
      · intro j _ hj
        rw [Sigma.ι_π_assoc, dite_eq_right (Ne.symm hj), zero_comp]
    exact congrArg (fun m => m.val.app (op W) x) h
  exact (QuotientAddGroup.eq_zero_iff _).1 (ConcreteCategory.congr_hom hq y)

end HodgeAtoms
