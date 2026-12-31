module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

public section
open CategoryTheory Limits AlgebraicGeometry
namespace HodgeAtoms

/-- The square obtained by pulling back `p : X ⟶ S` along `t ≫ b.inv`, followed by
`i : X ⟶ D` over `b : S ≅ B`, is a pullback square over `t : T ⟶ B`. -/
theorem qrrFibreSquare {X D S B T : Scheme.{0}} (p : X ⟶ S) (q : D ⟶ B)
    (i : X ⟶ D) (b : S ≅ B) (hi : i ≫ q = p ≫ b.hom) (t : T ⟶ B) :
    IsPullback (pullback.fst p (t ≫ b.inv)) (pullback.snd p (t ≫ b.inv)) (i ≫ q) t := by
  have hlow : IsPullback (t ≫ b.inv) (𝟙 T) b.hom t :=
    IsPullback.of_vert_isIso ⟨by
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]⟩
  have h := (IsPullback.of_hasPullback p (t ≫ b.inv)).paste_vert hlow
  rw [Category.comp_id, ← hi] at h
  exact h

end HodgeAtoms
