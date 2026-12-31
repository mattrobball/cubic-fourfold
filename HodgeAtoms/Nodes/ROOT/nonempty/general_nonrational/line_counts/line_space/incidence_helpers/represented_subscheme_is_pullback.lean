module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- A closed subscheme of X represents the pullback of a closed subscheme of Y along j exactly
when its inclusion square is Cartesian. -/
@[blueprint "line_space_represented_subscheme_is_pullback"]
theorem line_space_represented_subscheme_is_pullback
    {X Y : Scheme} (j : X ⟶ Y)
    (I : X.IdealSheafData) (J : Y.IdealSheafData)
    (hRep : ∀ (T : Scheme) (f : T ⟶ X),
      (∃ h : T ⟶ I.subscheme, h ≫ I.subschemeι = f) ↔
        ∃ g : T ⟶ J.subscheme, g ≫ J.subschemeι = f ≫ j) :
    ∃ r : I.subscheme ⟶ J.subscheme,
      r ≫ J.subschemeι = I.subschemeι ≫ j ∧
        CategoryTheory.IsPullback I.subschemeι r j J.subschemeι := by
  classical
  obtain ⟨r, hr⟩ := (hRep I.subscheme I.subschemeι).mp ⟨𝟙 _, by simp⟩
  have hlim : CategoryTheory.Limits.IsLimit
      (CategoryTheory.Limits.PullbackCone.mk I.subschemeι r hr.symm) := by
    let lift : ∀ s : CategoryTheory.Limits.PullbackCone j J.subschemeι,
        s.pt ⟶ I.subscheme := fun s =>
      Classical.choose ((hRep s.pt s.fst).mpr ⟨s.snd, s.condition.symm⟩)
    refine CategoryTheory.Limits.PullbackCone.IsLimit.mk hr.symm lift ?_ ?_ ?_
    · intro s
      exact Classical.choose_spec ((hRep s.pt s.fst).mpr ⟨s.snd, s.condition.symm⟩)
    · intro s
      apply (cancel_mono J.subschemeι).1
      calc
        (lift s ≫ r) ≫ J.subschemeι = (lift s ≫ I.subschemeι) ≫ j := by
          simp [Category.assoc, hr]
        _ = s.snd ≫ J.subschemeι := by
          rw [Classical.choose_spec ((hRep s.pt s.fst).mpr ⟨s.snd, s.condition.symm⟩), s.condition]
    · intro s m hm₁ hm₂
      apply (cancel_mono I.subschemeι).1
      exact hm₁.trans (Classical.choose_spec ((hRep s.pt s.fst).mpr ⟨s.snd, s.condition.symm⟩)).symm
  exact ⟨r, hr, CategoryTheory.IsPullback.of_isLimit hlim⟩

end HodgeAtoms
