module
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
import all HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- The underlying pseudofunctor of the stack of an algebraic space is the discrete pseudofunctor of
its underlying presheaf of sets. -/
theorem ofAlgSpace_toSchPseudofunctor (A : AlgSpace.{u}) :
    (ofAlgSpace A).toSchPseudofunctor =
      CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} A.obj := by
  rfl

/-- The stack of the algebraic space represented by a scheme is its scheme stack. -/
theorem ofAlgSpace_ofScheme_eq_schemeStack (S : Scheme.{u}) :
    ofAlgSpace (AlgSpace.ofScheme.obj S) = schemeStack S := by
  rfl

end HodgeAtoms.Stack
