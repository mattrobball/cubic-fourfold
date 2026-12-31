module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.monomialMean_intertwines

import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduction_intertwines
public section

open CategoryTheory Limits

namespace HodgeAtoms

/-- The constant coefficient of evaluation splits the embedding equivariantly. -/
theorem coinductionSplitProjector
    {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [HasZeroMorphisms C] [HasZeroMorphisms D]
    {P : C ⥤ D} {R : D ⥤ C} (a : P ⊣ R)
    {Q : D ⥤ E} {S : E ⥤ D} (b : Q ⊣ S)
    (A : C ⥤ D) [P.PreservesZeroMorphisms] [A.PreservesZeroMorphisms]
    (M B : D ⥤ E) (m : P ⋙ Q ≅ P ⋙ M) (k : A ⋙ Q ≅ P ⋙ B)
    {I : Type*} [One I] [DecidableEq I] {X Y : C}
    (x : P.obj X ≅ A.obj X) (y : P.obj Y ≅ A.obj Y)
    (s : I → (P.obj Y ⟶ P.obj Y)) (t : I → (Q.obj (P.obj Y) ⟶ Q.obj (P.obj Y)))
    (r : R.obj (P.obj Y) ⟶ Y) (r' : S.obj (Q.obj (P.obj Y)) ⟶ P.obj Y)
    (hr : ∀ i, a.homEquiv _ _ (s i) ≫ r = if i = 1 then 𝟙 Y else 0)
    (hr' : ∀ i, b.homEquiv _ _ (t i) ≫ r' = if i = 1 then 𝟙 (P.obj Y) else 0)
    (hp : ∀ f g : P.obj (R.obj (P.obj Y)) ⟶ P.obj Y,
      (∀ i, P.map (a.homEquiv _ _ (s i)) ≫ f = P.map (a.homEquiv _ _ (s i)) ≫ g) → f = g)
    (ha : ∀ f g : A.obj (R.obj (P.obj Y)) ⟶ P.obj Y,
      (∀ i, A.map (a.homEquiv _ _ (s i)) ≫ f = A.map (a.homEquiv _ _ (s i)) ≫ g) → f = g)
    (hs : s 1 = 𝟙 _)
    (hm : ∀ i, m.hom.app Y ≫ M.map (s i) ≫ m.inv.app Y = Q.map (s i) ≫ t i)
    (hk : ∀ i, k.hom.app Y ≫ B.map (s i) ≫ k.inv.app Y ≫ Q.map y.inv =
      Q.map y.inv ≫ t i)
    (α : P.obj X ⟶ P.obj Y)
    (hc : m.hom.app X ≫ M.map α ≫ m.inv.app Y =
      Q.map x.hom ≫ k.hom.app X ≫ B.map α ≫ k.inv.app Y ≫ Q.map y.inv)
    (h : Y ⟶ X) (he : P.map h ≫ α = 𝟙 _)
    (hd : ∀ f g : P.obj Y ⟶ A.obj X, Q.map f ≫ k.hom.app X ≫ B.map α =
      Q.map g ≫ k.hom.app X ≫ B.map α → f = g) :
    P.map h ≫ x.hom = y.hom ≫ A.map h ∧
    ∃ l : X ⟶ Y, h ≫ l = 𝟙 _ ∧ P.map (l ≫ h) ≫ x.hom = x.hom ≫ A.map (l ≫ h) := by
  have hi := coinductionEvaluation_intertwines m k x y α hc h he hd
  have hl := monomialMean_intertwines a b A M B m k x y s t r r' hr hr' hp ha hs hm hk α hc
  refine ⟨hi, a.homEquiv _ _ α ≫ r, ?_, ?_⟩
  · rw [← Category.assoc, ← a.homEquiv_naturality_left, he, ← hs, hr]
    simp
  · rw [P.map_comp, Category.assoc, hi, ← Category.assoc, hl, Category.assoc, ← A.map_comp]

end HodgeAtoms
