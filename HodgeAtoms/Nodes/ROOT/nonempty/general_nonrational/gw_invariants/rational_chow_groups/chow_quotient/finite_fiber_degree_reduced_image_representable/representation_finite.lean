module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_fiber_degree_reduced_image_representable.representation_finite.closed_source_representation_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_fiber_degree_reduced_image_representable.representation_finite.representation_finite_transport
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Every algebraic-space representation of a base change of the restricted map has finite
projection to the base scheme. -/
@[blueprint "stack_finite_fiber_degree_reduced_image_representable_representation_finite"]
theorem finitePointFiberDegree_reduced_image_representable_representation_finite
    {B : Scheme.{u}} {S X : StackOver B}
    (p : StackOver.Hom S X)
    (W : IntegralClosedSubstack S) (V : IntegralClosedSubstack X)
    (q : StackOver.Hom (W.W.toStackOver S) (V.W.toStackOver X))
    (hfac : Nonempty (((show W.W.toStack.toSchPseudofunctor ⟶ V.W.toStack.toSchPseudofunctor from
        q.left) ≫
        (show V.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
          (V.W.inclusionOver X).left)) ≅
      (show W.W.toStack.toSchPseudofunctor ⟶ S.X.toSchPseudofunctor from
        (W.W.inclusionOver S).left) ≫
        (show S.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from p.left)))
    (hfin : IsRepresentableWith
      (fun {Z : SchemePresheaf.{u}} {T : Scheme.{u}} (q : Z ⟶ yoneda.obj T) =>
        MorphismProperty.map (@IsFinite.{u}) yoneda q)
      p.left)
    (T : Scheme.{u})
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans V.W.toStack.toSchPseudofunctor)
    (R : SpaceRep q.left t) :
    MorphismProperty.map (@IsFinite.{u}) yoneda R.toBase := by
  classical
  have hclosed : ∀ R' : SpaceRep
      (((show W.W.toStack.toSchPseudofunctor ⟶ S.X.toSchPseudofunctor from
          (W.W.inclusionOver S).left) ≫
          (show S.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from p.left)))
        (t.vcomp (V.W.inclusionOver X).left),
      MorphismProperty.map (@IsFinite.{u}) yoneda R'.toBase := by
    intro R'
    exact finitePointFiberDegree_reduced_image_representable_closedSource_representation_finite
      p W.W hfin T (t.vcomp (V.W.inclusionOver X).left) R'
  exact finitePointFiberDegree_reduced_image_representable_representation_finite_transport
    (P := fun {Z : SchemePresheaf.{u}} {T : Scheme.{u}} (f : Z ⟶ yoneda.obj T) =>
      MorphismProperty.map (@IsFinite.{u}) yoneda f)
    p W.W V.W q hfac T t R hclosed

end HodgeAtoms.Stack
