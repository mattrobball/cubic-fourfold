module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.monomialMean_intertwines

import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduction_projector
import Mathlib.CategoryTheory.Adjunction.Limits

public section

open CategoryTheory Limits

namespace HodgeAtoms

/-- The constant coefficient of evaluation splits the embedding equivariantly. -/
theorem coinductionProjectorOfCoproduct
    {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [HasZeroMorphisms C] [HasZeroMorphisms D]
    {P : C ⥤ D} {R : D ⥤ C} (a : P ⊣ R)
    {Q : D ⥤ E} {S : E ⥤ D} (b : Q ⊣ S)
    (A : C ⥤ D) [P.PreservesZeroMorphisms] [A.PreservesZeroMorphisms]
    (M B : D ⥤ E) (m : P ⋙ Q ≅ P ⋙ M) (k : A ⋙ Q ≅ P ⋙ B)
    {I : Type*} [One I] [DecidableEq I] {X Y : C}
    (x : P.obj X ≅ A.obj X) (y : P.obj Y ≅ A.obj Y)
    (s : I → (P.obj Y ⟶ P.obj Y)) (t : I → (Q.obj (P.obj Y) ⟶ Q.obj (P.obj Y)))
    [P.IsLeftAdjoint] [A.IsLeftAdjoint]
    (hp : IsColimit (Cofan.mk (R.obj (P.obj Y)) fun i : I => a.homEquiv _ _ (s i)))
    (hq : IsColimit (Cofan.mk (S.obj (Q.obj (P.obj Y))) fun i : I => b.homEquiv _ _ (t i)))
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
  let r := hp.desc (Cofan.mk Y (fun i : I => if i = 1 then 𝟙 Y else 0))
  let r' := hq.desc (Cofan.mk (P.obj Y) (fun i : I => if i = 1 then 𝟙 (P.obj Y) else 0))
  refine coinductionSplitProjector a b A M B m k x y s t r r' ?_ ?_ ?_ ?_
    hs hm hk α hc h he hd
  · intro i
    exact hp.fac _ ⟨i⟩
  · intro i
    exact hq.fac _ ⟨i⟩
  · intro f g e
    apply (isColimitOfPreserves P hp).hom_ext
    exact fun i => e i.as
  · intro f g e
    apply (isColimitOfPreserves A hp).hom_ext
    exact fun i => e i.as

end HodgeAtoms
