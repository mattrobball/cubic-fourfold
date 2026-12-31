module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Pullbacks

public section

open CategoryTheory AlgebraicGeometry
open CategoryTheory.CartesianMonoidalCategory
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- The bijection between translations of `x` by an additive group object `G` and scheme
morphisms into `G ⊗ C` with prescribed projections. -/
theorem actionGroupoidArrowBijective {U : Scheme.{u}} (G C T : Over U)
    (a : G ⊗ C ⟶ C) (x y : T ⟶ C) :
    Function.Bijective (fun g : {g : T ⟶ G // lift g x ≫ a = y} =>
      (⟨(lift g.1 x).left, congrArg (fun f : T ⟶ C => f.left) (lift_snd g.1 x),
        congrArg (fun f : T ⟶ C => f.left) g.2⟩ :
        {u : T.left ⟶ (G ⊗ C).left //
          u ≫ (snd G C).left = x.left ∧ u ≫ a.left = y.left})) := by
  constructor
  · rintro ⟨g, hg⟩ ⟨h, hh⟩ hgh
    have hleft : (lift g x).left = (lift h x).left := congrArg Subtype.val hgh
    have hlift : lift g x = lift h x := Over.OverMorphism.ext hleft
    apply Subtype.ext
    calc g = lift g x ≫ fst G C := (lift_fst g x).symm
      _ = lift h x ≫ fst G C := by rw [hlift]
      _ = h := lift_fst h x
  · rintro ⟨u, hu1, hu2⟩
    let uO : T ⟶ G ⊗ C := Over.homMk u (by
      rw [← (snd G C).w, ← Category.assoc, hu1, x.w])
    have huO_snd : uO ≫ snd G C = x := by
      apply Over.OverMorphism.ext
      simpa [uO] using hu1
    have h_lift : lift (uO ≫ fst G C) x = uO := by
      calc lift (uO ≫ fst G C) x
          = lift (uO ≫ fst G C) (uO ≫ snd G C) := by rw [huO_snd]
        _ = uO ≫ lift (fst G C) (snd G C) :=
            (comp_lift uO (fst G C) (snd G C)).symm
        _ = uO := by rw [lift_fst_snd, Category.comp_id]
    refine ⟨⟨uO ≫ fst G C, ?_⟩, ?_⟩
    · rw [h_lift]
      apply Over.OverMorphism.ext
      simpa [uO] using hu2
    · apply Subtype.ext
      change (lift (uO ≫ fst G C) x).left = u
      rw [h_lift]
      exact Over.homMk_left u _

end HodgeAtoms.Stack
