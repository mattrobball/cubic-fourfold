module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell_public.stackTwoFibreProductCartesianSquare

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u


/-- The native two-fibre product square, with apex the two-fibre product stack, its two
projections and the canonical commutation modification, is two-Cartesian; on every test scheme
its comparison functor to the categorical pullback is the identity, sending `(x, u, α)` to
`(x, u, α)`. -/
@[blueprint "stack_two_fibre_product_cartesian_cell"]
theorem stackTwoFibreProductCartesianCell {X Y U : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X Y) (g : StackInGroupoids.Hom U Y) :
    @IsTwoCartesian (twoFibreProductStack f g) X U Y
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g) f g ∧
    (stackTwoFibreProductCartesianSquare f g).apex =
      (twoFibreProductStack f g).toSchPseudofunctor ∧
    (stackTwoFibreProductCartesianSquare f g).fst = TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g ∧
    (stackTwoFibreProductCartesianSquare f g).snd = TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g ∧
    (stackTwoFibreProductCartesianSquare f g).comm = twoFibreProductComm.{u, u + 1} f g ∧
    ∀ b : Scheme.{u}ᵒᵖ,
      (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
        (f.app ⟨b⟩).toFunctor (g.app ⟨b⟩).toFunctor
        ((twoFibreProductStack f g).toSchPseudofunctor.obj ⟨b⟩)).obj
        ({ fst := ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g).app ⟨b⟩).toFunctor
           snd := ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g).app ⟨b⟩).toFunctor
           iso := Cat.Hom.toNatIso
             (Pseudofunctor.StrongTrans.isoApp (twoFibreProductComm.{u, u + 1} f g) ⟨b⟩) } :
          CategoricalPullback.CatCommSqOver (f.app ⟨b⟩).toFunctor (g.app ⟨b⟩).toFunctor
            ((twoFibreProductStack f g).toSchPseudofunctor.obj ⟨b⟩)) =
        𝟭 (CategoricalPullback (f.app ⟨b⟩).toFunctor (g.app ⟨b⟩).toFunctor) := by
  refine ⟨⟨stackTwoFibreProductCartesianSquare f g, rfl, HEq.rfl, HEq.rfl⟩, rfl, rfl, rfl, rfl,
    fun b => ?_⟩
  let e := twoFibreProductComm.{u, u + 1} f g
  have cell : Pseudofunctor.StrongTrans.isoApp e ⟨b⟩ =
      { hom := e.hom.as.app ⟨b⟩, inv := e.inv.as.app ⟨b⟩
        hom_inv_id := congrArg (fun m => m.as.app ⟨b⟩) e.hom_inv_id
        inv_hom_id := congrArg (fun m => m.as.app ⟨b⟩) e.inv_hom_id } :=
    Iso.ext (Pseudofunctor.StrongTrans.isoApp_hom e ⟨b⟩)
  erw [cell]
  rfl

/-- The native two-fibre product square is a two-Cartesian square of stacks:
with apex the two-fibre product stack and its two projections, the witness is
the square built above. -/
theorem stackTwoFibreProductCartesianCell_isTwoCartesian {X Y U : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X Y) (g : StackInGroupoids.Hom U Y) :
    @IsTwoCartesian (twoFibreProductStack f g) X U Y
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g) f g :=
  (stackTwoFibreProductCartesianCell f g).1

end HodgeAtoms.Stack
