module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.fixed_component_localization_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- A morphism from the ambient stack to a scheme has the same values on the equivariant inclusion
of a fixed component and on the inclusion of the component followed by the evaluation. -/
@[blueprint "HodgeAtoms.Stack.FixedComponentLocalizationInclusion.underlying_evaluation"]
theorem FixedComponentLocalizationInclusion.underlying_evaluation {k : Type u} [Field k] {r : ℕ}
    {X : AffineEquivariantDMStack k r} {L : StackOver (Spec (CommRingCat.of k))}
    {ev : StackOver.Hom L X.toStackOver} {c : ConnectedComponents (StackPoints L.X)}
    (Inc : FixedComponentLocalizationInclusion X ev c) {W : Scheme.{u}}
    (f : StackInGroupoids.Hom X.toStackOver.X (schemeStack W)) (Z : Scheme.{u}) (v) :
    let T := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    ((((coherentActionUnderlyingMap T Inc.stack
        (trivialCoherentAction (yonedaGrp.obj T) Inc.stack.val) X.stack X.action
        Inc.equivariant).left.vcomp f).app ⟨op Z⟩).toFunctor.obj v).down.as =
      (((Inc.component.left.vcomp (ev.left.vcomp f)).app ⟨op Z⟩).toFunctor.obj v).down.as := by
  intro T
  let a : (StackOver.ofSlice Inc.stack.val Inc.stack.property.1 Inc.stack.property.2).X.toSchPseudofunctor ⟶
      X.toStackOver.X.toSchPseudofunctor :=
    (coherentActionUnderlyingMap T Inc.stack
      (trivialCoherentAction (yonedaGrp.obj T) Inc.stack.val) X.stack X.action
      Inc.equivariant).left
  let b : (StackOver.ofSlice Inc.stack.val Inc.stack.property.1 Inc.stack.property.2).X.toSchPseudofunctor ⟶
      X.toStackOver.X.toSchPseudofunctor :=
    Inc.component.left.vcomp ev.left
  let q : X.toStackOver.X.toSchPseudofunctor ⟶ (schemeStack W).toSchPseudofunctor := f
  let θ : a ≅ b := Inc.overEvaluation
  have h : (a ≫ q : _ ⟶ (schemeStack W).toSchPseudofunctor) = b ≫ q :=
    hom_schemeStack_eq_of_iso (Bicategory.whiskerRightIso θ q)
  have h' := congrArg (fun q : StackInGroupoids.Hom
      (StackOver.ofSlice Inc.stack.val Inc.stack.property.1 Inc.stack.property.2).X (schemeStack W) =>
    ((q.app ⟨op Z⟩).toFunctor.obj v).down.as) h
  exact h'

end HodgeAtoms.Stack
