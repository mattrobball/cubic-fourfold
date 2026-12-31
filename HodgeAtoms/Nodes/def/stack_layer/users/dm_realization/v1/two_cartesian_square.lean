module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.groupoid_valued
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

/-!
# 2-cartesian squares of groupoid-valued pseudofunctors

Split out of `dm_realization/v1.lean` (moved verbatim; names and statements unchanged)
so that its users do not rebuild when the lemmas there change.
-/

@[expose] public section

open CategoryTheory Limits Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v u₁ v₁

attribute [local instance] CategoryTheory.uliftCategory

/-- A 2-cartesian square over `f : F ⟶ G` and `g : H ⟶ G` on the opposite of a category `B`.
The pseudofunctors `F`, `G` and `H` have groupoid fibres. The apex `P` has projections to `F` and
`H` and an invertible modification filling the square. At every base object the comparison
functor from `P(b)` to the categorical pullback `F(b) ×_{G(b)} H(b)` is an equivalence. -/
@[blueprint "def.stack_layer.users.dm_realization.v1.two_cartesian_square"]
structure TwoCartesianSquare {B : Type u} [Category.{v} B]
    {F G H : Pseudofunctor (LocallyDiscrete Bᵒᵖ) Cat.{v₁, u₁}} (f : F ⟶ G) (g : H ⟶ G) where
  isGroupoidValued_source : IsGroupoidValued F
  isGroupoidValued_target : IsGroupoidValued G
  isGroupoidValued_base : IsGroupoidValued H
  /-- The apex of the square. -/
  apex : Pseudofunctor (LocallyDiscrete Bᵒᵖ) Cat.{v₁, u₁}
  /-- The projection to `F`. -/
  fst : apex ⟶ F
  /-- The projection to `H`. -/
  snd : apex ⟶ H
  /-- The invertible modification filling the square. -/
  comm : fst ≫ f ≅ snd ≫ g
  isEquivalence : ∀ b : Bᵒᵖ,
    ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
      (f.app ⟨b⟩).toFunctor (g.app ⟨b⟩).toFunctor (apex.obj ⟨b⟩)).obj
      ({ fst := (fst.app ⟨b⟩).toFunctor
         snd := (snd.app ⟨b⟩).toFunctor
         iso := Cat.Hom.toNatIso
           (Pseudofunctor.StrongTrans.isoApp comm ⟨b⟩) } :
        CategoricalPullback.CatCommSqOver (f.app ⟨b⟩).toFunctor (g.app ⟨b⟩).toFunctor
          (apex.obj ⟨b⟩))).IsEquivalence

end HodgeAtoms.Stack
