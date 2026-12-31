module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
import Mathlib.CategoryTheory.Adjunction.Limits
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduction_split


public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.evaluation_law
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.evaluation_law
public section
open CategoryTheory Limits
namespace HodgeAtoms
/-- Apply the coefficient splitting to the evaluation of a map. -/
theorem IsCoinductionEvaluation.split
    {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [HasZeroMorphisms C] [HasZeroMorphisms D]
    {P : C ⥤ D} {R : D ⥤ C} (a : P ⊣ R)
    {Q : D ⥤ E} {S : E ⥤ D} (b : Q ⊣ S)
    (A : C ⥤ D) [P.PreservesZeroMorphisms] [A.PreservesZeroMorphisms]
    (M B : D ⥤ E) (m : P ⋙ Q ≅ P ⋙ M) (k : A ⋙ Q ≅ P ⋙ B)
    (z : A ⋙ M ≅ A ⋙ B) {X Y : C}
    (x : P.obj X ≅ A.obj X) (y : P.obj Y ≅ A.obj Y)
    (ha : A.IsLeftAdjoint)
    (hb : ∃ (I : Type 1) (i₀ : I)
      (s : I → (P.obj Y ⟶ P.obj Y)) (t : I → (Q.obj (P.obj Y) ⟶ Q.obj (P.obj Y))),
      Nonempty (IsColimit (Cofan.mk (R.obj (P.obj Y)) fun i : I => a.homEquiv _ _ (s i))) ∧
      Nonempty (IsColimit (Cofan.mk (S.obj (Q.obj (P.obj Y))) fun i : I => b.homEquiv _ _ (t i))) ∧
      s i₀ = 𝟙 _ ∧
      (∀ i, m.hom.app Y ≫ M.map (s i) ≫ m.inv.app Y = Q.map (s i) ≫ t i) ∧
      ∀ i, k.hom.app Y ≫ B.map (s i) ≫ k.inv.app Y ≫ Q.map y.inv = Q.map y.inv ≫ t i)
    (hy : M.map y.inv ≫ m.inv.app Y =
      z.hom.app Y ≫ B.map y.inv ≫ k.inv.app Y ≫ Q.map y.inv)
    (h : Y ⟶ X) (he : IsCoinductionEvaluation m k z y x h) :
    P.map h ≫ x.hom = y.hom ≫ A.map h ∧
    ∃ l : X ⟶ Y, h ≫ l = 𝟙 _ ∧ P.map (l ≫ h) ≫ x.hom = x.hom ≫ A.map (l ≫ h) := by
  have : P.IsLeftAdjoint := a.isLeftAdjoint
  unfold IsCoinductionEvaluation at he
  obtain ⟨ev, hv, ht, hd⟩ := he
  exact coinductionEvaluation_split a b A M B m k z x y hb hy h ev hv ht hd

end HodgeAtoms
