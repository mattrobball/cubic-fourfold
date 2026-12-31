module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.groupSchemeActionProjectionPseudofunctor

/-!
# The equivariant quasi-coherent derived category

For a coherent action of a group scheme on an fppf stack, define the equivariant
quasi-coherent derived category on the algebraic quotient stack.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u



/-- The fibre product of the stack of `G` with `Y` over the stack of `S`. -/
def groupSchemeActionProduct {S : Scheme.{u}} (G : Over S) (Y : StackOver S) : StackOver S where
  X := twoFibreProductStack (schemeOverStack G).toBase Y.toBase
  toBase := groupSchemeActionProjectionPseudofunctor G Y ≫ Y.toBase



end HodgeAtoms.Stack
