module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.monomialMean_intertwines

import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduction_coproduct
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduction_translation
import Mathlib.CategoryTheory.Adjunction.Limits

public section

open CategoryTheory Limits

namespace HodgeAtoms

/-- The constant coefficient of evaluation splits the embedding equivariantly. -/
theorem coinductionEvaluation_split
    {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [HasZeroMorphisms C] [HasZeroMorphisms D]
    {P : C ⥤ D} {R : D ⥤ C} (a : P ⊣ R)
    {Q : D ⥤ E} {S : E ⥤ D} (b : Q ⊣ S)
    (A : C ⥤ D) [P.PreservesZeroMorphisms] [A.PreservesZeroMorphisms]
    (M B : D ⥤ E) (m : P ⋙ Q ≅ P ⋙ M) (k : A ⋙ Q ≅ P ⋙ B)
    (z : A ⋙ M ≅ A ⋙ B) {X Y : C}
    (x : P.obj X ≅ A.obj X) (y : P.obj Y ≅ A.obj Y)
    [P.IsLeftAdjoint] [A.IsLeftAdjoint]
    (hb : ∃ (I : Type 1) (i₀ : I)
      (s : I → (P.obj Y ⟶ P.obj Y)) (t : I → (Q.obj (P.obj Y) ⟶ Q.obj (P.obj Y))),
      Nonempty (IsColimit (Cofan.mk (R.obj (P.obj Y)) fun i : I => a.homEquiv _ _ (s i))) ∧
      Nonempty (IsColimit (Cofan.mk (S.obj (Q.obj (P.obj Y))) fun i : I => b.homEquiv _ _ (t i))) ∧
      s i₀ = 𝟙 _ ∧
      (∀ i, m.hom.app Y ≫ M.map (s i) ≫ m.inv.app Y = Q.map (s i) ≫ t i) ∧
      ∀ i, k.hom.app Y ≫ B.map (s i) ≫ k.inv.app Y ≫ Q.map y.inv = Q.map y.inv ≫ t i)
    (hy : M.map y.inv ≫ m.inv.app Y =
      z.hom.app Y ≫ B.map y.inv ≫ k.inv.app Y ≫ Q.map y.inv)
    (h : Y ⟶ X) (ev : P.obj X ⟶ A.obj Y) (he : P.map h ≫ ev = y.hom)
    (ht : m.hom.app X ≫ M.map ev ≫ z.hom.app Y =
      Q.map x.hom ≫ k.hom.app X ≫ B.map ev)
    (hd : ∀ f g : P.obj Y ⟶ A.obj X, Q.map f ≫ k.hom.app X ≫ B.map ev =
      Q.map g ≫ k.hom.app X ≫ B.map ev → f = g) :
    P.map h ≫ x.hom = y.hom ≫ A.map h ∧
    ∃ l : X ⟶ Y, h ≫ l = 𝟙 _ ∧ P.map (l ≫ h) ≫ x.hom = x.hom ≫ A.map (l ≫ h) := by
  classical
  obtain ⟨I, i₀, s, t, ⟨hp⟩, ⟨hq⟩, hs, hm, hk⟩ := hb
  letI : One I := ⟨i₀⟩
  refine coinductionProjectorOfCoproduct a b A M B m k x y s t hp hq hs hm hk
    (ev ≫ y.inv) (coinductionEvaluation_mean m k x y z ev hy ht) h ?_ ?_
  · rw [← Category.assoc, he, y.hom_inv_id]
  · intro f g hf
    apply hd
    apply (cancel_mono (B.map y.inv)).1
    simpa only [B.map_comp, Category.assoc] using hf

end HodgeAtoms
