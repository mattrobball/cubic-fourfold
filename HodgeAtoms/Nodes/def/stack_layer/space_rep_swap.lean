module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation

/-! # Swapping the two factors of an algebraic-space representation

For a pseudofunctor `G` on schemes, schemes `U` and `T`, strong transformations `a : h_U ⟶ G`
and `t : h_T ⟶ G`, and an algebraic-space representation `R : SpaceRep a t` of `h_U ×_G h_T`,
`SpaceRep.swap R : SpaceRep t a` represents `h_T ×_G h_U` by the same algebraic space, obtained
by postcomposing the fibrewise equivalence with `TauCeti.Stack.twoFiberProduct.swap a t` (whose
fibrewise functor is `CategoricalPullback.swap`).
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Swapping the two factors of a representing algebraic space: the same algebraic space, with
the fibrewise comparison equivalence postcomposed with the 2-fibre product swap
`TauCeti.Stack.twoFiberProduct.swap` (fibrewise `CategoricalPullback.swap`), and naturality
transported along the naturality of the swap. -/
@[blueprint "def.stack_layer.space_rep_swap"]
def SpaceRep.swap {G : SchPseudofunctor.{u}} {U T : Scheme.{u}}
    {a : (schemeStack U).toSchPseudofunctor.StrongTrans G}
    {t : (schemeStack T).toSchPseudofunctor.StrongTrans G}
    (R : SpaceRep a t) : SpaceRep t a where
  space := R.space
  isAlgebraicSpace := R.isAlgebraicSpace
  equiv b := R.equiv b ⋙
    ((TauCeti.Stack.twoFiberProduct.swap a t).app ⟨b⟩).toFunctor
  isEquivalence b := by
    have h1 := R.isEquivalence b
    have h2 := TauCeti.Stack.twoFiberProduct.isEquivalence_swap_app.{u + 1, u}
      (α := a) (β := t) ⟨b⟩
    exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ h1 h2
  naturality {b b'} u :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (R.naturality u) _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (R.equiv b)
        (Cat.Hom.toNatIso
          ((TauCeti.Stack.twoFiberProduct.swap a t).naturality u.toLoc)) ≪≫
      (Functor.associator _ _ _).symm

end HodgeAtoms.Stack
