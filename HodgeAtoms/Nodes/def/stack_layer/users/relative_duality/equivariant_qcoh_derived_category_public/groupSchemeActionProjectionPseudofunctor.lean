module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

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


/-- Second projection of the action product, at the pseudofunctor universes of `SchPseudofunctor`. -/
def groupSchemeActionProjectionPseudofunctor {S : Scheme.{u}} (G : Over S) (Y : StackOver S) :=
  TauCeti.Stack.twoFiberProduct.snd.{u + 1, u, u, u + 1} (schemeOverStack G).toBase Y.toBase




end HodgeAtoms.Stack
