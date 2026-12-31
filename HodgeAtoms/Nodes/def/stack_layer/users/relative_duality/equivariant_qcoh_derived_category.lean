module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category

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

/-- The Yoneda stack `h_G` over `h_S`, with structure morphism induced by `G ⟶ S`. -/
@[blueprint "HodgeAtoms.Stack.schemeOverStack"]
abbrev schemeOverStack {S : Scheme.{u}} (G : Over S) : StackOver S :=
  StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map G.hom))





end HodgeAtoms.Stack
