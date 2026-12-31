module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.str
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.open_substack_of_open_public.fullSubstackLift
public import Mathlib.CategoryTheory.Groupoid.Grpd.Basic

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- For stacks `X`, `Y`, and `Z` over `B` and morphisms `f : X ⟶ Y`, `g : Z ⟶ Y` over `B`,
the first projection from their 2-fibre product over `B` to `X` is a morphism over `B`. -/
noncomputable def StackOver.twoFibreProductFst {B : Scheme.{u}} {X Y Z : StackOver B}
    (f : StackOver.Hom X Y) (g : StackOver.Hom Z Y) :
    StackOver.Hom (StackOver.twoFibreProduct f g) X :=
  CategoryTheory.Over.homMk (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
    (CategoryTheory.Over.Hom.left f) (CategoryTheory.Over.Hom.left g)) (by
    apply strongTrans_eq_of_pt
    intro T x
    change X.str x.fst = X.str x.fst
    rfl)


end HodgeAtoms.Stack
