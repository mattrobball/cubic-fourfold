module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.Stack.transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_fiber_degree_reduced_image_representable.representation_finite.representation_finite_transport.sup_fully_faithful

/-! # Transport of a representation along the fully faithful inclusion of a closed substack

A representation of `W ×_V h_T` by an algebraic space serves equally well for
`W ×_X h_T` under the composite `W ⟶ S ⟶ X`, with the same representing space and the same
projection to `h_T`, because the inclusion of the target closed substack has fully faithful
components.
-/

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Limits CategoricalPullback
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A property of the projection of a representation transfers across a compatible restriction
square and the fully faithful inclusion of the target closed substack. -/
@[blueprint "stack_finite_fiber_degree_reduced_image_representable_representation_finite_transport"]
theorem finitePointFiberDegree_reduced_image_representable_representation_finite_transport
    {P : BaseHomProperty.{u}} {B : Scheme.{u}} {S X : StackOver B}
    (p : StackOver.Hom S X)
    (W : ClosedSubstack S.X) (V : ClosedSubstack X.X)
    (q : StackOver.Hom (W.toStackOver S) (V.toStackOver X))
    (hfac : Nonempty (((show W.toStack.toSchPseudofunctor ⟶ V.toStack.toSchPseudofunctor from
        q.left) ≫
        (show V.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
          (V.inclusionOver X).left)) ≅
      (show W.toStack.toSchPseudofunctor ⟶ S.X.toSchPseudofunctor from
        (W.inclusionOver S).left) ≫
        (show S.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from p.left)))
    (T : Scheme.{u})
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans V.toStack.toSchPseudofunctor)
    (R : SpaceRep q.left t)
    (hproperty : ∀ R' : SpaceRep
      (((show W.toStack.toSchPseudofunctor ⟶ S.X.toSchPseudofunctor from
          (W.inclusionOver S).left) ≫
          (show S.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from p.left)))
        (t.vcomp (V.inclusionOver X).left),
      P R'.toBase) :
    P R.toBase := by
  obtain ⟨β⟩ := hfac
  exact hproperty
    (spaceRep_transport β (Iso.refl _) (closedSubstack_inclusionOver_fullyFaithful X V) R)

end HodgeAtoms.Stack
