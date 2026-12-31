module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic

/-! # A scheme as a stack

The stack in setoids `h_U` of a scheme `U` (any universe, no base): the stack of the fppf sheaf
`T ↦ Hom(T, U)` on all schemes.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The stack `h_U` of a scheme `U`: the stack in setoids of its functor of points
`T ↦ Hom(T, U)`, which is an fppf sheaf because the fppf topology is subcanonical. -/
@[blueprint "def.stack_layer.scheme_stack"]
def schemeStack (U : Scheme.{u}) : StackInGroupoids.{u} :=
  TauCeti.AlgebraicGeometry.StackInGroupoids.ofSheaf ⟨yoneda.obj U,
    (isSheaf_iff_isSheaf_of_type _ _).2
      (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)⟩

end HodgeAtoms.Stack
