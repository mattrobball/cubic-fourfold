module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

namespace HodgeAtoms

/-- Transport along a face preserves the tensor comparison when the two
triangles of inverse images are monoidal. -/
theorem monoidalFaceTensor
    {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    {F G : C ⥤ D} {K : D ⥤ E} {P A : C ⥤ E}
    [F.LaxMonoidal] [G.LaxMonoidal] [K.LaxMonoidal] [P.LaxMonoidal] [A.LaxMonoidal]
    (p : F ⋙ K ≅ P) (a : G ⋙ K ≅ A)
    [NatTrans.IsMonoidal p.hom] [NatTrans.IsMonoidal a.hom]
    {X Y : C} (x : F.obj X ⟶ G.obj X) (y : F.obj Y ⟶ G.obj Y)
    (z : F.obj (X ⊗ Y) ⟶ G.obj (X ⊗ Y))
    (hz : μ F X Y ≫ z = (x ⊗ₘ y) ≫ μ G X Y) :
    μ P X Y ≫ p.inv.app (X ⊗ Y) ≫ K.map z ≫ a.hom.app (X ⊗ Y) =
      ((p.inv.app X ≫ K.map x ≫ a.hom.app X) ⊗ₘ
       (p.inv.app Y ≫ K.map y ≫ a.hom.app Y)) ≫ μ A X Y := by
  have h : μ (F ⋙ K) X Y ≫ K.map z =
      (K.map x ⊗ₘ K.map y) ≫ μ (G ⋙ K) X Y := by
    change (μ K _ _ ≫ K.map (μ F X Y)) ≫ K.map z =
      (K.map x ⊗ₘ K.map y) ≫ μ K _ _ ≫ K.map (μ G X Y)
    rw [Category.assoc, ← K.map_comp, hz]
    rw [μ_natural_assoc, K.map_comp]
  rw [NatTrans.IsMonoidal.tensor_assoc, ← Category.assoc (μ (F ⋙ K) X Y),
    h, Category.assoc, NatTrans.IsMonoidal.tensor]
  simp only [tensorHom_comp_tensorHom_assoc]

end HodgeAtoms
