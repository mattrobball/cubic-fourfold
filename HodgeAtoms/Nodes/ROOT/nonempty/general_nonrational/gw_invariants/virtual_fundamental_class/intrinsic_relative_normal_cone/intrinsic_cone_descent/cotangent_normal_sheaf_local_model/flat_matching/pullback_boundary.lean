module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.CategoryTheory.Shift.Adjunction

public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
namespace HodgeAtoms.Stack

/-- Verify all three arrows of the chart triangle on the total site.
Only the adjoints of the vertical comparisons must be invertible. -/
theorem chartTriangle_of_pullback_boundary
    {C D : Type*} [Category* C] [Category* D]
    [HasShift C ℤ] [HasShift D ℤ] [HasZeroObject C] [HasZeroObject D]
    [Preadditive C] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated C] [Pretriangulated D]
    {L : C ⥤ D} {R : D ⥤ C} [R.CommShift ℤ] [R.IsTriangulated] (adj : L ⊣ R)
    {A B I : C} {X Y Z : D}
    (i : L.obj A ⟶ X) (j : L.obj B ⟶ Y) (k : L.obj I ⟶ Z)
    [IsIso (adj.homEquiv A X i)] [IsIso (adj.homEquiv B Y j)] [IsIso (adj.homEquiv I Z k)]
    {f : X ⟶ Y} {g : Y ⟶ Z} {δ : Z ⟶ X⟦(1 : ℤ)⟧}
    (ht : Triangle.mk f g δ ∈ distTriang D)
    (a : A ⟶ B) (b : B ⟶ I) (d : I ⟶ A⟦(1 : ℤ)⟧)
    (ha : L.map a ≫ j = i ≫ f)
    (hb : L.map b ≫ k = j ≫ g)
    (hd : letI := adj.leftAdjointCommShift ℤ
          L.map d ≫ (L.commShiftIso 1).hom.app A ≫ i⟦(1 : ℤ)⟧' = k ≫ δ) :
    Triangle.mk a b d ∈ distTriang C := by
  let := adj.leftAdjointCommShift ℤ
  have := adj.commShift_of_rightAdjoint ℤ
  refine isomorphic_distinguished _ (R.map_distinguished _ ht) _
    (Triangle.isoMk _ _ (asIso (adj.homEquiv A X i)) (asIso (adj.homEquiv B Y j))
      (asIso (adj.homEquiv I Z k)) ?_ ?_ ?_)
  · change a ≫ adj.homEquiv B Y j = adj.homEquiv A X i ≫ R.map f
    rw [← adj.homEquiv_naturality_left, ha, adj.homEquiv_naturality_right]
  · change b ≫ adj.homEquiv I Z k = adj.homEquiv B Y j ≫ R.map g
    rw [← adj.homEquiv_naturality_left, hb, adj.homEquiv_naturality_right]
  · change d ≫ (adj.homEquiv A X i)⟦(1 : ℤ)⟧' =
      adj.homEquiv I Z k ≫ R.map δ ≫ (R.commShiftIso 1).hom.app X
    rw [← Category.assoc, ← adj.homEquiv_naturality_right, ← hd,
      adj.homEquiv_naturality_left, Category.assoc]
    have hu := adj.unit_app_commShiftIso_hom_app ℤ (1 : ℤ) A
    rw [Functor.commShiftIso_comp_hom_app] at hu
    simp only [Adjunction.homEquiv_apply, Functor.map_comp, Category.assoc,
      Functor.commShiftIso_hom_naturality, ← hu]

end HodgeAtoms.Stack
