module

public import Mathlib.CategoryTheory.Whiskering

public section
open CategoryTheory
namespace HodgeAtoms.Stack

/-- Evaluate the pasted square comparison used to compose the two
augmentation maps on a common base chart. -/
theorem bigJFixed_square_app
    {A B C D E F : Type*} [Category* A] [Category* B] [Category* C]
    [Category* D] [Category* E] [Category* F]
    {U : A ⥤ D} {V : B ⥤ E} {W : C ⥤ F}
    {H : A ⥤ B} {I : B ⥤ C} {J : A ⥤ C} {P : D ⥤ E} {Q : E ⥤ F} {N : D ⥤ F}
    {u : H ⋙ V ≅ U ⋙ P} {v : I ⋙ W ≅ V ⋙ Q} {w : J ⋙ W ≅ U ⋙ N}
    {j : J ≅ H ⋙ I} {n : P ⋙ Q ≅ N}
    (h : w = Functor.isoWhiskerRight j W ≪≫ H.associator I W ≪≫ H.isoWhiskerLeft v ≪≫
      (H.associator V Q).symm ≪≫ Functor.isoWhiskerRight u Q ≪≫ U.associator P Q ≪≫
      U.isoWhiskerLeft n) (Z : A) :
    w.hom.app Z = W.map (j.hom.app Z) ≫ v.hom.app (H.obj Z) ≫
      Q.map (u.hom.app Z) ≫ n.hom.app (U.obj Z) := by
  rw [h]
  simp

end HodgeAtoms.Stack
