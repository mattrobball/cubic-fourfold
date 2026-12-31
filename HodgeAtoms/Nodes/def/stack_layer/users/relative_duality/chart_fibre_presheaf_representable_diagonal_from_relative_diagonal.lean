module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
public import Mathlib.CategoryTheory.Limits.Shapes.Diagonal

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- A representable target diagonal and a representable relative diagonal imply a representable
source diagonal. -/
@[blueprint "chart_fibre_presheaf_representable_diagonal_from_relative_diagonal"]
theorem representableDiagonal_of_representableRelativeDiagonal
    {F G : SchemePresheaf.{u}} (f : F ⟶ G)
    (hf : yoneda.relativelyRepresentable (pullback.diagonal f))
    (hG : RepresentableDiagonal G) : RepresentableDiagonal F := by
  let m : pullback f f ⟶ F ⨯ F := prod.lift (pullback.fst f f) (pullback.snd f f)
  let q : pullback f f ⟶ G := pullback.fst f f ≫ f
  have h_pb : IsPullback m q (prod.map f f) (diag G) := by
    refine ⟨⟨by ext <;> simp [m, q, pullback.condition]⟩,
      ⟨PullbackCone.IsLimit.mk _ ?_ ?_ ?_ ?_⟩⟩
    · intro s
      have hs₁ : s.fst ≫ prod.fst ≫ f = s.snd := by
        simpa using congrArg (fun k => k ≫ prod.fst) s.condition
      have hs₂ : s.fst ≫ prod.snd ≫ f = s.snd := by
        simpa using congrArg (fun k => k ≫ prod.snd) s.condition
      exact pullback.lift (s.fst ≫ prod.fst) (s.fst ≫ prod.snd) (hs₁.trans hs₂.symm)
    · intro s
      ext <;> simp [m]
    · intro s
      simpa [q, Category.assoc] using
        (show (s.fst ≫ prod.fst) ≫ f = s.snd by
          simpa using congrArg (fun k => k ≫ prod.fst) s.condition)
    · intro s t htm htq
      apply pullback.hom_ext
      · calc
          t ≫ pullback.fst f f = t ≫ m ≫ prod.fst := by simp [m]
          _ = s.fst ≫ prod.fst := by
            simpa [Category.assoc] using congrArg (fun k => k ≫ prod.fst) htm
          _ = pullback.lift (s.fst ≫ prod.fst) (s.fst ≫ prod.snd)
                ((show s.fst ≫ prod.fst ≫ f = s.snd by
                    simpa using congrArg (fun k => k ≫ prod.fst) s.condition).trans
                  (show s.fst ≫ prod.snd ≫ f = s.snd by
                    simpa using congrArg (fun k => k ≫ prod.snd) s.condition).symm) ≫
                pullback.fst f f := by simp
      · calc
          t ≫ pullback.snd f f = t ≫ m ≫ prod.snd := by simp [m]
          _ = s.fst ≫ prod.snd := by
            simpa [Category.assoc] using congrArg (fun k => k ≫ prod.snd) htm
          _ = pullback.lift (s.fst ≫ prod.fst) (s.fst ≫ prod.snd)
                ((show s.fst ≫ prod.fst ≫ f = s.snd by
                    simpa using congrArg (fun k => k ≫ prod.fst) s.condition).trans
                  (show s.fst ≫ prod.snd ≫ f = s.snd by
                    simpa using congrArg (fun k => k ≫ prod.snd) s.condition).symm) ≫
                pullback.snd f f := by simp
  have h_m : yoneda.relativelyRepresentable m :=
    MorphismProperty.of_isPullback h_pb.flip (representableDiagonal_iff_diag.1 hG)
  have h_diag : pullback.diagonal f ≫ m = diag F := by
    ext <;> simp [m]
  apply representableDiagonal_iff_diag.2
  rw [← h_diag]
  exact MorphismProperty.comp_mem yoneda.relativelyRepresentable
    (pullback.diagonal f) m hf h_m

end HodgeAtoms.Stack
