module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.comm_eq_of_square_eq.api

public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory Limits Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v w t

theorem isEquivalence_of_twoCartesianSquareAt {B : Type u} [Category.{v} B]
    {F G H Y : Pseudofunctor (LocallyDiscrete Bᵒᵖ) Cat.{w, t}}
    {f : F ⟶ G} {g : H ⟶ G} {k : Y ⟶ F} {p : Y ⟶ H}
    (cell : k ≫ f ≅ p ≫ g) (sq : TwoCartesianSquareAt f g k p) (hcomm : sq.comm = cell) :
    ∀ b : Bᵒᵖ,
      ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
        (f.app ⟨b⟩).toFunctor (g.app ⟨b⟩).toFunctor (Y.obj ⟨b⟩)).obj
        ⟨(k.app ⟨b⟩).toFunctor, (p.app ⟨b⟩).toFunctor,
          Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cell ⟨b⟩)⟩).IsEquivalence := by
  have aux : ∀ (Q : TwoCartesianSquare f g)
      (Y' : Pseudofunctor (LocallyDiscrete Bᵒᵖ) Cat.{w, t})
      (k' : Y' ⟶ F) (p' : Y' ⟶ H) (c' : k' ≫ f ≅ p' ≫ g),
      Q.apex = Y' → HEq Q.fst k' → HEq Q.snd p' → HEq Q.comm c' →
      ∀ b : Bᵒᵖ,
        ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
          (f.app ⟨b⟩).toFunctor (g.app ⟨b⟩).toFunctor (Y'.obj ⟨b⟩)).obj
          ⟨(k'.app ⟨b⟩).toFunctor, (p'.app ⟨b⟩).toFunctor,
            Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp c' ⟨b⟩)⟩).IsEquivalence := by
    intro Q Y' k' p' c' hapex hfst hsnd hcomm'
    subst hapex
    cases eq_of_heq hfst
    cases eq_of_heq hsnd
    cases eq_of_heq hcomm'
    exact Q.isEquivalence
  exact aux sq.square Y k p cell sq.apex_eq sq.fst_heq sq.snd_heq
    (sq.comm_heq.symm.trans (heq_of_eq hcomm))

end HodgeAtoms.Stack
