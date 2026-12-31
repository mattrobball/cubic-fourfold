module

public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack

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

/-- The fibre functor of a strict pairing into a stack fibre product over an arbitrary stack. -/
def schemeStackPullbackPairApp {G : StackInGroupoids.{u}}
    {f' : StackInGroupoids.Hom F G} {g' : StackInGroupoids.Hom H G}
    (A' : StackInGroupoids.Hom K F) (B' : StackInGroupoids.Hom K H)
    (h' : Pseudofunctor.StrongTrans.vcomp A' f' = Pseudofunctor.StrongTrans.vcomp B' g')
    (V : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    K.toSchPseudofunctor.obj V ⥤ (twoFibreProductStack f' g').toSchPseudofunctor.obj V :=
  (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
    (f'.app V).toFunctor (g'.app V).toFunctor (K.toSchPseudofunctor.obj V)).obj
    { fst := (A'.app V).toFunctor
      snd := (B'.app V).toFunctor
      iso := eqToIso (congrArg (fun k : StackInGroupoids.Hom K G =>
        (k.app V).toFunctor) h') }




end Pair

end HodgeAtoms
