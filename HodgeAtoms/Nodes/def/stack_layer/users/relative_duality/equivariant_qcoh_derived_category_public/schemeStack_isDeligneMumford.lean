module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford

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




/-- The stack of a scheme is a Deligne–Mumford stack. -/
theorem schemeStack_isDeligneMumford (S : Scheme.{u}) : IsDeligneMumford (schemeStack S) :=
  algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj S)


end HodgeAtoms.Stack
