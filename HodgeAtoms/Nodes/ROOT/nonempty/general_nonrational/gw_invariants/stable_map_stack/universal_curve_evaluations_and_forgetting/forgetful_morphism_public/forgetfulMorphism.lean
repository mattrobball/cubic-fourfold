module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stable_map_slice_pseudofunctor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism_public.forgetfulMorphismOn

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

universe u

namespace HodgeAtoms.Stack








/-- Forget the target map of a stable marked map, retaining the entire marked curve. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism"]
def forgetfulMorphism {S Y : Scheme.{u}} (sY : Y ⟶ S) (n : ℕ) :
    ((stableMapSlicePseudofunctor sY n).comp (catULift.{u + 1})).StrongTrans
      ((Functor.toPseudofunctor (Functor.op (Over.forget S))).comp
        (markedCurveFamilies.{u} n)) := by
  letI := private_decl% (stableMapObjectProperty_isClosed sY n)
  exact forgetfulMorphismOn (stableMapObjectProperty sY n)

end HodgeAtoms.Stack
