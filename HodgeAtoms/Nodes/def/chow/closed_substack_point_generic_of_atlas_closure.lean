module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
public import HodgeAtoms.Nodes.«def».chow.stack_points_topology
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- If the closure of the image of a point in the ambient stack equals the image of a
surjective étale atlas of the closed substack, then the point's closure in the substack
is the entire underlying space of the substack. -/
@[blueprint "closed_substack_point_generic_of_atlas_closure"]
theorem ClosedSubstack.point_generic_of_atlas_closure
    {B : Scheme.{u}} (X : StackOver B) (W : ClosedSubstack X.X) (ξ : StackPoints X.X)
    {U : Scheme.{u}} (a : StackInGroupoids.Hom (schemeStack U) W.toStack)
    (ha : IsRepresentableWith (HoldsViaSome @Etale) a)
    (hs : IsRepresentableWith (HoldsViaSome @Surjective) a)
    (hclosure : closure {ξ} = Set.range
      (StackPoints.ofScheme (a.vcomp (W.inclusionOver X).left)))
    {T : Scheme.{u}} (x : W.toStack.toSchPseudofunctor.obj (.mk (op T))) (t : T)
    (ht : StackPoints.ofObj (((W.inclusionOver X).left.app (.mk (op T))).toFunctor.obj x) t = ξ) :
    IsGenericPoint (StackPoints.ofObj x t) Set.univ := by
  have haSmooth : IsRepresentableWith (HoldsViaSome @Smooth) a := by
    refine ⟨ha.1, ha.2.1, fun S b => ?_⟩
    obtain ⟨R, p, hp⟩ := ha.2.2 S b
    let _ : Etale (yoneda.preimage (p.a ≫ R.toBase)) := hp
    exact ⟨R, p, inferInstance⟩
  let A : SmoothAtlas W.toStack.toSchPseudofunctor := ⟨U, a, haSmooth, hs⟩
  have hsurj : Function.Surjective (StackPoints.ofScheme a) :=
    smoothAtlas_pointOfScheme_surjective W.toStack A
  let i : StackPoints W.toStack → StackPoints X.X := W.pointsMap
  have hcomp (u : U) : i (StackPoints.ofScheme a u) =
      StackPoints.ofScheme (a.vcomp (W.inclusionOver X).left) u := rfl
  have hξ : i (StackPoints.ofObj x t) = ξ := ht
  have hrange : Set.range (StackPoints.ofScheme (a.vcomp (W.inclusionOver X).left)) =
      Set.range i := by
    ext y
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨StackPoints.ofScheme a u, hcomp u⟩
    · rintro ⟨w, rfl⟩
      obtain ⟨u, rfl⟩ := hsurj w
      exact ⟨u, (hcomp u).symm⟩
  have hi : Topology.IsEmbedding i := W.pointsMap_embedding
  rw [isGenericPoint_def, hi.closure_eq_preimage_closure_image, Set.image_singleton,
    hξ, hclosure, hrange, Set.preimage_range]

end HodgeAtoms.Stack
