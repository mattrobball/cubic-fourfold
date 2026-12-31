module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The canonical square for the stack two-fibre product, with its projections
and commutation modification. -/
def stackTwoFibreProductCartesianSquare {X Y U : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X Y) (g : StackInGroupoids.Hom U Y) :
    TwoCartesianSquare f g where
  isGroupoidValued_source := X.isGroupoid
  isGroupoidValued_target := Y.isGroupoid
  isGroupoidValued_base := U.isGroupoid
  apex := (twoFibreProductStack f g).toSchPseudofunctor
  fst := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g
  snd := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g
  comm := twoFibreProductComm.{u, u + 1} f g
  isEquivalence b := by
    let e := twoFibreProductComm.{u, u + 1} f g
    have cell : Pseudofunctor.StrongTrans.isoApp e ⟨b⟩ =
        { hom := e.hom.as.app ⟨b⟩, inv := e.inv.as.app ⟨b⟩
          hom_inv_id := congrArg (fun m => m.as.app ⟨b⟩) e.hom_inv_id
          inv_hom_id := congrArg (fun m => m.as.app ⟨b⟩) e.inv_hom_id } :=
      Iso.ext (Pseudofunctor.StrongTrans.isoApp_hom e ⟨b⟩)
    erw [cell]
    change (𝟭 (CategoricalPullback (f.app ⟨b⟩).toFunctor (g.app ⟨b⟩).toFunctor)).IsEquivalence
    infer_instance



end HodgeAtoms.Stack
