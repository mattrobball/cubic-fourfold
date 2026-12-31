module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom

/-!
# The 2-fibre product of stacks over a base scheme

For stacks `X`, `Y`, `Z` over a scheme `B` and morphisms `f : X ⟶ Y`, `g : Z ⟶ Y` over `B`, the
2-fibre product `X ×_Y Z` as a stack over `B`, with structure map through the first factor.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The 2-fibre product `X ×_Y Z` of morphisms `f : X ⟶ Y`, `g : Z ⟶ Y` of stacks over a scheme
`B`, as a stack over `B`: the stack in groupoids `twoFibreProductStack f g`, with structure map
the first projection `X ×_Y Z ⟶ X` followed by the structure map `X ⟶ h_B`. -/
@[blueprint "def.stack_layer.users.vector_bundle_homotopy.two_fibre_product_over"]
def StackOver.twoFibreProduct {B : Scheme.{u}} {X Y Z : StackOver B} (f : StackOver.Hom X Y)
    (g : StackOver.Hom Z Y) : StackOver B where
  X := twoFibreProductStack (CategoryTheory.Over.Hom.left f) (CategoryTheory.Over.Hom.left g)
  toBase := Pseudofunctor.StrongTrans.vcomp
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (CategoryTheory.Over.Hom.left f)
      (CategoryTheory.Over.Hom.left g)) X.toBase

end HodgeAtoms.Stack
