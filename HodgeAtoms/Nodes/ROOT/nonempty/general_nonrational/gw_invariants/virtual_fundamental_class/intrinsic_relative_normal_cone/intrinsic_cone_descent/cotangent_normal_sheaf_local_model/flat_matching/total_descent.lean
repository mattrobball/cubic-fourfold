module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.CategoryTheory.Adjunction.Basic

public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
namespace HodgeAtoms.Stack

/-- Descend a total-site triangle along the augmentation. The first map is
the adjoint of the comparison on the total site. We retain the connecting
map explicitly to compute its effect on the conormal sheaf. -/
theorem chartTriangle_of_totalSite
    {C D : Type*} [Category* C] [Category* D]
    [HasShift C ℤ] [HasShift D ℤ] [HasZeroObject C] [HasZeroObject D]
    [Preadditive C] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated C] [Pretriangulated D]
    {L : C ⥤ D} {R : D ⥤ C} [R.CommShift ℤ] [R.IsTriangulated] (adj : L ⊣ R)
    {A I : C} {X Y Z B : D} (i : L.obj A ≅ X) (j : Y ≅ B) (k : I ≅ R.obj Z)
    [IsIso (adj.unit.app A)]
    {f : X ⟶ Y} {g : Y ⟶ Z} {δ : Z ⟶ X⟦(1 : ℤ)⟧}
    (ht : Triangle.mk f g δ ∈ distTriang D)
    (a : L.obj A ⟶ B) (b : R.obj B ⟶ I)
    (ha : i.hom ≫ f ≫ j.hom = a)
    (hb : b ≫ k.hom = R.map (j.inv ≫ g)) :
    let e := asIso (adj.unit.app A) ≪≫ R.mapIso i
    Triangle.mk (adj.homEquiv A B a) b
      (k.hom ≫ R.map δ ≫ (R.commShiftIso 1).hom.app X ≫ e.inv⟦(1 : ℤ)⟧') ∈ distTriang C := by
  intro e
  refine isomorphic_distinguished _ (R.map_distinguished _ ht) _
    (Triangle.isoMk _ _ e (R.mapIso j.symm) k ?_ ?_ ?_)
  · simp [Functor.mapTriangle, e, Adjunction.homEquiv_apply, ← ha, ← Functor.map_comp]
  · simp [Functor.mapTriangle, hb]
  · change (_ ≫ _ ≫ _ ≫ _) ≫ e.hom⟦(1 : ℤ)⟧' = _
    simp [Functor.mapTriangle, ← Functor.map_comp]

end HodgeAtoms.Stack
