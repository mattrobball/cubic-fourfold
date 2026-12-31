module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.monomialMean_intertwines

public section

open CategoryTheory Limits

namespace HodgeAtoms

/-- Translation of evaluation and the inverse cocycle imply the mean equation. -/
theorem coinductionEvaluation_mean
    {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {P A : C ⥤ D} {Q M B : D ⥤ E} (m : P ⋙ Q ≅ P ⋙ M) (k : A ⋙ Q ≅ P ⋙ B)
    {X Y : C} (x : P.obj X ≅ A.obj X) (y : P.obj Y ≅ A.obj Y)
    (z : A ⋙ M ≅ A ⋙ B) (ev : P.obj X ⟶ A.obj Y)
    (hy : M.map y.inv ≫ m.inv.app Y =
      z.hom.app Y ≫ B.map y.inv ≫ k.inv.app Y ≫ Q.map y.inv)
    (ht : m.hom.app X ≫ M.map ev ≫ z.hom.app Y =
      Q.map x.hom ≫ k.hom.app X ≫ B.map ev) :
    m.hom.app X ≫ M.map (ev ≫ y.inv) ≫ m.inv.app Y =
      Q.map x.hom ≫ k.hom.app X ≫ B.map (ev ≫ y.inv) ≫ k.inv.app Y ≫ Q.map y.inv := by
  rw [M.map_comp, B.map_comp, Category.assoc, hy, ← Category.assoc (M.map ev),
    ← Category.assoc, ht]
  simp only [Category.assoc]

end HodgeAtoms
