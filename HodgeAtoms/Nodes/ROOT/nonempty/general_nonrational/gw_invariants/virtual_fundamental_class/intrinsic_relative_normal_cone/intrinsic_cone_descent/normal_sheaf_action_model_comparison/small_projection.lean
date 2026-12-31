module

public import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_of_fibred_functor

public section

open CategoryTheory
open Pseudofunctor.CoGrothendieck (map)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Recover the projection of a small model across an equivalence over the test category. -/
theorem normalSmallProjection {C B : Type*} [Category* C] [Category* B]
    {G X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{0, 1}}
    (hX : ∀ U : Cᵒᵖ, IsGroupoid (X.obj ⟨U⟩))
    (q : B ⥤ C) (E : X.CoGrothendieck ⥤ B) [E.IsEquivalence]
    (hE : E ⋙ q = Pseudofunctor.CoGrothendieck.forget X)
    (M : G.CoGrothendieck ⥤ B) (hM : M ⋙ q = Pseudofunctor.CoGrothendieck.forget G) :
    ∃ π : G ⟶ X, Nonempty (map π ⋙ E ≅ M) := by
  let I := E.asEquivalence.inverse
  let c : I ⋙ E ≅ 𝟭 B := E.asEquivalence.counitIso
  let over : (M ⋙ I) ⋙ Pseudofunctor.CoGrothendieck.forget X ≅
      Pseudofunctor.CoGrothendieck.forget G :=
    Functor.associator M I _ ≪≫ Functor.isoWhiskerLeft M
      (Functor.isoWhiskerLeft I (eqToIso hE.symm) ≪≫ (Functor.associator I E q).symm ≪≫
        Functor.isoWhiskerRight c q ≪≫ Functor.leftUnitor q) ≪≫ eqToIso hM
  obtain ⟨π, j, -⟩ := HodgeAtoms.strongTrans_of_fibredFunctor hX (M ⋙ I) over
  exact ⟨π, ⟨Functor.isoWhiskerRight j E ≪≫ Functor.associator M I E ≪≫
    Functor.isoWhiskerLeft M c ≪≫ Functor.rightUnitor M⟩⟩

end HodgeAtoms.Stack
