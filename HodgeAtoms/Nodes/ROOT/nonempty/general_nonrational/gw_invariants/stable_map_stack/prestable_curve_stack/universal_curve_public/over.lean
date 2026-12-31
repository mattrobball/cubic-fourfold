module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.UniversalPrestableCurve

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u





/-- The total pseudofunctor of the universal curve restricted to schemes over any base scheme. -/
def UniversalPrestableCurve.over {n : ℕ} (C : UniversalPrestableCurve.{u} n) (S : Scheme.{u}) :
    Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{u, u + 1} :=
  (Over.forget S).op.toPseudofunctor.comp C.data.curve



end HodgeAtoms.Stack
