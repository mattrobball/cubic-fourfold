module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Perfect.Approximation.OpenSubscheme

public noncomputable section
open CategoryTheory
namespace HodgeAtoms.Stack.CotangentLocal

/-- Pull a full conormal square through a square of ringed topoi. The
restriction on the étale side is identified by an exact comparison. -/
theorem conormalPullback_paste {A B C E : Type*}
    [Category* A] [Category* B] [Category* C] [Category* E]
    (W O : A ⥤ B) (T : A ⥤ C) (L : C ⥤ E) (S : B ⥤ E)
    (e : W ≅ O) (σ : T ⋙ L ≅ W ⋙ S)
    {X Y : A} {X' Y' : B} {Z : C} {Z' : E}
    (c : X ⟶ Y) (c' : X' ⟶ Y') (δ : O.obj X ≅ X') (z : O.obj Y ⟶ Y')
    (y : T.obj Y ⟶ Z) (y' : S.obj Y' ⟶ Z') (q : L.obj Z ⟶ Z')
    (hc : O.map c ≫ z = δ.hom ≫ c')
    (hq : L.map y ≫ q = σ.hom.app Y ≫ S.map (e.hom.app Y ≫ z) ≫ y') :
    L.map (T.map c ≫ y) ≫ q =
      (σ.hom.app X ≫ S.map (e.hom.app X ≫ δ.hom)) ≫ (S.map c' ≫ y') := by
  have hn := σ.hom.naturality c
  simp only [Functor.comp_map] at hn
  rw [L.map_comp, Category.assoc, hq, ← Category.assoc, hn, Category.assoc,
    ← Category.assoc (S.map _), ← S.map_comp, reassoc_of% (e.hom.naturality c), hc,
    ← Category.assoc (e.hom.app X), S.map_comp, Category.assoc, Category.assoc]

end HodgeAtoms.Stack.CotangentLocal
