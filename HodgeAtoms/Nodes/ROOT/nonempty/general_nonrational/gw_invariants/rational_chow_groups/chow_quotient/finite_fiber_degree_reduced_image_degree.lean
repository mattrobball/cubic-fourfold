module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_fiber_degree_closed_substack_inclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_fiber_degree_isomorphic_maps_points
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- A field-valued point lifted through a closed-substack factorization has the same finite
fibre degree for the restricted map and for the original map. -/
@[blueprint "stack_finite_fiber_degree_reduced_image_degree"]
theorem finitePointFiberDegree_reduced_image_degree {B : Scheme.{u}}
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
      p.left)
    (hq : IsRepresentableWith
      (fun {Z : SchemePresheaf.{u}} {T : Scheme.{u}} (q : Z ⟶ yoneda.obj T) =>
        MorphismProperty.map (@IsFinite.{u}) yoneda q)
      q.left)
    {F : Type u} [Field F]
    (r : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) X.X)
    (rV : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) V.W.toStack)
    (h2cell : Nonempty (((show (schemeStack (Spec (CommRingCat.of F))).toSchPseudofunctor ⟶
        V.W.toStack.toSchPseudofunctor from rV) ≫
        (show V.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
          (ClosedSubstack.inclusionOver X V.W).left)) ≅
      (show (schemeStack (Spec (CommRingCat.of F))).toSchPseudofunctor ⟶
        X.X.toSchPseudofunctor from r))) :
    finitePointFiberDegree ((ClosedSubstack.inclusionOver S W.W).left.vcomp p.left) r =
      finitePointFiberDegree q.left rV := by
  classical
  have hfac' :
      Nonempty ((show W.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
        (ClosedSubstack.inclusionOver S W.W).left.vcomp p.left) ≅
        (show W.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
          q.left.vcomp (V.W.inclusionOver X).left)) := by
    rcases hfac with ⟨h⟩
    exact ⟨h.symm⟩
  have h2cell' :
      Nonempty ((show (schemeStack (Spec (CommRingCat.of F))).toSchPseudofunctor ⟶
        X.X.toSchPseudofunctor from r) ≅
        (show (schemeStack (Spec (CommRingCat.of F))).toSchPseudofunctor ⟶
          X.X.toSchPseudofunctor from rV.vcomp (V.W.inclusionOver X).left)) := by
    rcases h2cell with ⟨h⟩
    exact ⟨h.symm⟩
  calc
    finitePointFiberDegree ((ClosedSubstack.inclusionOver S W.W).left.vcomp p.left) r =
        finitePointFiberDegree (q.left.vcomp (V.W.inclusionOver X).left)
          (rV.vcomp (V.W.inclusionOver X).left) :=
      finitePointFiberDegree_isomorphic_maps_points hfac' h2cell'
    _ = finitePointFiberDegree q.left rV :=
      (finitePointFiberDegree_closedSubstack_inclusion V.W q rV).symm

end HodgeAtoms.Stack
