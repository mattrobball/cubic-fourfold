module

import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair
public import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory

namespace HodgeAtoms

universe u

attribute [local instance] CategoryTheory.uliftCategory


section Pair

variable {S : Scheme.{u}} {K F H : StackInGroupoids.{u}}
  {f : StackInGroupoids.Hom F (schemeStack S)}
  {g : StackInGroupoids.Hom H (schemeStack S)}
  (A : StackInGroupoids.Hom K F) (B : StackInGroupoids.Hom K H)
  (h : Pseudofunctor.StrongTrans.vcomp A f = Pseudofunctor.StrongTrans.vcomp B g)




/-- The second projection of the strict pairing is its second input. -/
theorem schemeStackPullbackPair_snd :
    Pseudofunctor.StrongTrans.vcomp (schemeStackPullbackPair A B h)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g) = B := by
  apply cat_strongTrans_ext
  · intro V
    rfl
  · intro V W v x
    exact heq_of_eq ((CategoryTheory.Pseudofunctor.StrongTrans.comp_naturality_hom_app (schemeStackPullbackPair A B h)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g) v x).trans (Category.comp_id _))

end Pair

end HodgeAtoms
