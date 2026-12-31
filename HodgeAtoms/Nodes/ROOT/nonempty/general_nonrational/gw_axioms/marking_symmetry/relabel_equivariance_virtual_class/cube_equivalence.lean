module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.CategoryTheory.TwoFibreProduct.SquareComparisonCube

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

/-- An endomorphism of a pullback square is an equivalence at the apex if
the other three functors are equivalences and the comparison cube commutes. -/
theorem isEquivalence_of_relabelCube
    {X A B C : Type*} [Category* X] [Category* A] [Category* B] [Category* C]
    {F : A ⥤ B} {G : C ⥤ B} (S : CategoricalPullback.CatCommSqOver F G X)
    (u : X ⥤ X) (r : A ⥤ A) (b : B ⥤ B) (c : C ⥤ C)
    (s : u ⋙ S.fst ≅ S.fst ⋙ r) (t : u ⋙ S.snd ≅ S.snd ⋙ c)
    (e : r ⋙ F ≅ F ⋙ b) (d : c ⋙ G ≅ G ⋙ b)
    (h : ∀ x, F.map (s.hom.app x) ≫ e.hom.app (S.fst.obj x) ≫ b.map (S.iso.hom.app x) =
      S.iso.hom.app (u.obj x) ≫ G.map (t.hom.app x) ≫ d.hom.app (S.snd.obj x))
    [r.IsEquivalence] [c.IsEquivalence] [b.IsEquivalence]
    (hS : ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback F G X).obj S).IsEquivalence) :
    u.IsEquivalence := by
  have hm : (Stacks.CategoryTheory.Limits.CategoricalPullback.map F G r c b F G d.symm.symm e.symm).IsEquivalence :=
    Stacks.CategoryTheory.induced_isEquivalence_of_isEquivalence _ _ _ _ _
  have hi := Stacks.CategoryTheory.Limits.CategoricalPullback.CatCommSqOver.comparisonCubeIso
    S S u r b c s.symm t.symm e.symm d.symm (by
      intro x
      apply (cancel_epi (e.hom.app (S.fst.obj x))).mp
      apply (cancel_epi (F.map (s.hom.app x))).mp
      simp only [Iso.symm_hom, Iso.hom_inv_id_app_assoc]
      rw [← Category.assoc, ← Category.assoc, Category.assoc _ (e.hom.app _) _, h x]
      simp [← Functor.map_comp])
  have := Functor.isEquivalence_of_iso hi
  exact Functor.isEquivalence_of_comp_right u
    ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback F G X).obj S)

end HodgeAtoms.Stack
