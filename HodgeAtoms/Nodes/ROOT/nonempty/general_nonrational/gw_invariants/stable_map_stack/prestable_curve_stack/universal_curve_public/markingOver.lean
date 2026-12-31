module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.restrictMorphism

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u







/-- The tautological markings of the universal curve restricted to schemes over the base scheme. -/
def UniversalPrestableCurve.markingOver {n : ℕ} (C : UniversalPrestableCurve.{u} n)
    (S : Scheme.{u}) (i : Fin n) :
    ((Over.forget S).op.toPseudofunctor.comp (markedCurveStack n)).StrongTrans (C.over S) :=
  UniversalPrestableCurve.restrictMorphism S (C.data.marking i)

end HodgeAtoms.Stack
