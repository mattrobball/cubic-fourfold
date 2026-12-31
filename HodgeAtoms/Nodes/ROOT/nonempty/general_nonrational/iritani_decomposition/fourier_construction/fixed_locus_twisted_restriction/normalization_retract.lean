module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.CategoryTheory.Triangulated.Elementary

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory

namespace HodgeAtoms.Stack

/-- The fibre of the projected node evaluation splits off the glued complex.
The two completions need not be mutual inverses on the small fibre, so correct
the projection by the inverse of their composite there. -/
theorem bigJFixed_normalization_retract
    {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [Pretriangulated C]
    {U V Z B D : C} {a : U ⟶ V} {b : V ⟶ Z} {δ : Z ⟶ U⟦(1 : ℤ)⟧}
    (norm : Triangle.mk a b δ ∈ distTriang C)
    (R : Retract B V) (N : Retract D Z)
    (hb : b ≫ N.r ≫ N.i = R.r ≫ R.i ≫ b) :
    ∃ (A : C) (P : Retract A U), a ≫ R.r ≫ R.i = P.r ≫ P.i ≫ a ∧
      δ ≫ P.r⟦(1 : ℤ)⟧' ≫ P.i⟦(1 : ℤ)⟧' = N.r ≫ N.i ≫ δ := by
  obtain ⟨A, f, h, small⟩ := distinguished_cocone_triangle₁ (R.i ≫ b ≫ N.r)
  have hi : (R.i ≫ b ≫ N.r) ≫ N.i = R.i ≫ b := by
    simp only [Category.assoc, hb, R.retract_assoc]
  have hr : b ≫ N.r = R.r ≫ R.i ≫ b ≫ N.r := by
    rw [← Category.assoc R.i, ← Category.assoc, ← hb, Category.assoc, Category.assoc,
      N.retract, Category.comp_id]
  obtain ⟨i, fi, ih⟩ := complete_distinguished_triangle_morphism₁ _ _ small norm R.i N.i hi
  obtain ⟨r, ar, rd⟩ := complete_distinguished_triangle_morphism₁ _ _ norm small R.r N.r hr
  change A ⟶ U at i
  change U ⟶ A at r
  change f ≫ R.i = i ≫ a at fi
  change h ≫ i⟦(1 : ℤ)⟧' = N.i ≫ δ at ih
  change a ≫ R.r = r ≫ f at ar
  change δ ≫ r⟦(1 : ℤ)⟧' = N.r ≫ h at rd
  have ef : (i ≫ r) ≫ f = f := by
    rw [Category.assoc, ← ar, ← Category.assoc, ← fi, Category.assoc, R.retract, Category.comp_id]
  have eh : h ≫ (i ≫ r)⟦(1 : ℤ)⟧' = h := by
    rw [Functor.map_comp, ← Category.assoc, ih, Category.assoc, rd, N.retract_assoc]
  let T := Triangle.mk f (R.i ≫ b ≫ N.r) h
  let φ : T ⟶ T := Triangle.homMk T T (i ≫ r) (𝟙 B) (𝟙 D)
      (by exact (Category.comp_id f).trans ef.symm)
      (by exact (Category.comp_id (R.i ≫ b ≫ N.r)).trans (Category.id_comp _).symm)
      (by exact eh.trans (Category.id_comp h).symm)
  have : IsIso (i ≫ r) := by
    change IsIso φ.hom₁
    exact isIso₁_of_isIso₂₃ φ small small (by change IsIso (𝟙 B); infer_instance)
      (by change IsIso (𝟙 D); infer_instance)
  refine ⟨A, ⟨i, r ≫ inv (i ≫ r), by rw [← Category.assoc, IsIso.hom_inv_id]⟩, ?_, ?_⟩
  · have e : inv (i ≫ r) ≫ f = f := by rw [IsIso.inv_comp_eq, ef]
    change a ≫ R.r ≫ R.i = (r ≫ inv (i ≫ r)) ≫ i ≫ a
    rw [← Category.assoc, ar, Category.assoc, fi, Category.assoc, ← fi, ← Category.assoc (inv _), e]
  · have e : h ≫ (inv (i ≫ r))⟦(1 : ℤ)⟧' = h := by
      rw [Functor.map_inv, IsIso.comp_inv_eq, eh]
    change δ ≫ (r ≫ inv (i ≫ r))⟦(1 : ℤ)⟧' ≫ i⟦(1 : ℤ)⟧' = _
    rw [Functor.map_comp, ← Category.assoc, ← Category.assoc, rd, Category.assoc N.r h, e,
      Category.assoc, ih]

end HodgeAtoms.Stack
