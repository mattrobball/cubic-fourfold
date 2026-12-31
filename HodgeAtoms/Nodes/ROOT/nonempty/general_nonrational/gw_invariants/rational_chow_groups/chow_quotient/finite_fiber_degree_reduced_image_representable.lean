module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_fiber_degree_reduced_image_representable.as_space
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_fiber_degree_reduced_image_representable.representation_finite
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Finite representability descends to the map between integral closed substacks when the
composite to the ambient stack agrees with the restriction of the original finite map. -/
@[blueprint "stack_finite_fiber_degree_reduced_image_representable"]
theorem finitePointFiberDegree_reduced_image_representable {B : Scheme.{u}}
    {S X : StackOver B}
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
      p.left) :
    IsRepresentableWith
      (fun {Z : SchemePresheaf.{u}} {T : Scheme.{u}} (q : Z ⟶ yoneda.obj T) =>
        MorphismProperty.map (@IsFinite.{u}) yoneda q)
      q.left := by
  classical
  have hrep : IsRepresentableWith
      (fun {Z : SchemePresheaf.{u}} {T : Scheme.{u}} (q : Z ⟶ yoneda.obj T) => True)
      q.left :=
    finitePointFiberDegree_reduced_image_representable_asSpace p W V q hfac hfin
  have hfinite : ∀ (T : Scheme.{u})
      (t : (schemeStack T).toSchPseudofunctor.StrongTrans V.W.toStack.toSchPseudofunctor)
      (R : SpaceRep q.left t),
      MorphismProperty.map (@IsFinite.{u}) yoneda R.toBase :=
    finitePointFiberDegree_reduced_image_representable_representation_finite
      p W V q hfac hfin
  rcases hrep with ⟨hW, hV, hR⟩
  refine ⟨hW, hV, fun T t => ?_⟩
  obtain ⟨R, _⟩ := hR T t
  exact ⟨R, hfinite T t R⟩

end HodgeAtoms.Stack
