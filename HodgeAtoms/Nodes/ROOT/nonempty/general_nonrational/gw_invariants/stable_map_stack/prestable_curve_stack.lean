module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Restrict the marked prestable-curve pseudofunctor to schemes over `S`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack"]
def prestableCurveStack (n : ℕ) (S : Scheme.{u}) :
    Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{u, u + 1} :=
  (Over.forget S).op.toPseudofunctor.comp (markedCurveStack n)

end HodgeAtoms.Stack
