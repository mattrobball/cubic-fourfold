module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.decent_algebraic_space

/-!
# Integral algebraic spaces, and integrality of coarse spaces of integral substacks

New-layer restatement (all schemes of a universe `u`; algebraic spaces are TauCeti's `AlgSpace`;
stacks over any base scheme `B`) of the old `integralAlgebraicSpace` and
`integral_coarse_moduli_space` (stated there over `Spec ℂ`; nothing in them uses the complex
numbers). The old definition carried the coarse-moduli setting as parameters; integrality is a
property of the algebraic space alone, so here it takes only the space.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- An algebraic space `M` is integral when it is decent, every étale presentation `U → M` by a
scheme has reduced source `U`, and its topological space of points `|M|` is irreducible. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.integral_algebraic_space"]
def integralAlgebraicSpace (M : AlgSpace.{u}) : Prop :=
  decentAlgebraicSpace M ∧
    (∀ π : EtalePresentation M.obj, IsReduced π.U) ∧
      IrreducibleSpace (Points M.obj)


end HodgeAtoms.Stack
