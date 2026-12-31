module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.monomialMean_intertwines

public section

open CategoryTheory Limits

namespace HodgeAtoms

/-- An embedding evaluating to the identity intertwines the two actions. -/
theorem coinductionEvaluation_intertwines
    {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {P A : C ⥤ D} {Q M B : D ⥤ E} (m : P ⋙ Q ≅ P ⋙ M) (k : A ⋙ Q ≅ P ⋙ B)
    {X Y : C} (x : P.obj X ≅ A.obj X) (y : P.obj Y ≅ A.obj Y)
    (α : P.obj X ⟶ P.obj Y)
    (hc : m.hom.app X ≫ M.map α ≫ m.inv.app Y =
      Q.map x.hom ≫ k.hom.app X ≫ B.map α ≫ k.inv.app Y ≫ Q.map y.inv)
    (h : Y ⟶ X) (he : P.map h ≫ α = 𝟙 _)
    (hd : ∀ f g : P.obj Y ⟶ A.obj X, Q.map f ≫ k.hom.app X ≫ B.map α =
      Q.map g ≫ k.hom.app X ≫ B.map α → f = g) :
    P.map h ≫ x.hom = y.hom ≫ A.map h := by
  apply hd
  apply (cancel_mono (k.inv.app Y ≫ Q.map y.inv)).1
  have hm := m.hom.naturality h
  have hk := k.hom.naturality h
  change Q.map (P.map h) ≫ m.hom.app X = m.hom.app Y ≫ M.map (P.map h) at hm
  change Q.map (A.map h) ≫ k.hom.app X = k.hom.app Y ≫ B.map (P.map h) at hk
  simp only [Q.map_comp, Category.assoc]
  rw [← hc, ← Category.assoc, hm, Category.assoc, ← M.map_comp_assoc, he,
    M.map_id, Category.id_comp, m.hom_inv_id_app]
  rw [← Category.assoc (Q.map (A.map h)), hk, Category.assoc (k.hom.app Y),
    ← B.map_comp_assoc, he, B.map_id, Category.id_comp, k.hom_inv_id_app_assoc,
    ← Q.map_comp, y.hom_inv_id, Q.map_id]
  rfl

end HodgeAtoms
