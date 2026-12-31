module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_isClosed_range
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
import HodgeAtoms.Nodes.«def».chow.stack_points_quasi_sober
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

/-- Generic point of an integral closed substack: its closure is the image of any
surjective étale atlas followed by the closed inclusion. -/
@[blueprint "stack_rational_cycle_basis_comparison_generic_point"]
theorem rationalCycleBasisGenericPoint {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (_hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (W : IntegralClosedSubstack X) :
    ∃ ξ : StackPoints X.X, ∀ (U : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack U) W.W.toStack),
      IsRepresentableWith (HoldsViaSome @Etale) t →
      IsRepresentableWith (HoldsViaSome @Surjective) t →
      closure {ξ} = Set.range (StackPoints.ofScheme
        (t.vcomp (ClosedSubstack.inclusionOver X W.W).left)) := by
  let : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology W.W.toStack
  let : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
    dmFiniteTypeProperStacks.pointsTopology X.X
  have := W.irreducible
  obtain ⟨ι, hι, hι_mk⟩ := ClosedSubstack.exists_isClosedEmbedding_points W.W
  have hιeq : ι = W.W.pointsMap := by
    funext p
    induction p using Quot.ind with
    | _ a => exact hι_mk ⟨a.S, a.isSpecOfField, a.x⟩
  have hZc : @IsClosed (StackPoints X.X) _ (Set.range W.W.pointsMap) :=
    ClosedSubstack.pointsMap_isClosed_range W.W
  have hZi : @IsIrreducible (StackPoints X.X) _ (Set.range W.W.pointsMap) := by
    have h := (IrreducibleSpace.isIrreducible_univ _).image ι hι.continuous.continuousOn
    rw [Set.image_univ, hιeq] at h
    exact h
  have : QuasiSober (StackPoints X.X) := stackPoints_quasiSober X _hX
  obtain ⟨ξ, hξ⟩ := QuasiSober.sober hZi hZc
  refine ⟨ξ, fun U t hE hS => ?_⟩
  rw [hξ.def]
  have hcomp : ∀ y : U, StackPoints.ofScheme
      (t.vcomp (ClosedSubstack.inclusionOver X W.W).left) y =
        W.W.pointsMap (StackPoints.ofScheme t y) := fun y => rfl
  have hsmooth : IsRepresentableWith (HoldsViaSome @Smooth) t := by
    refine ⟨hE.1, hE.2.1, fun T s => ?_⟩
    obtain ⟨R, π, hπ⟩ := hE.2.2 T s
    exact ⟨R, π, by have := hπ; infer_instance⟩
  have hsurj : Function.Surjective (StackPoints.ofScheme t) :=
    smoothAtlas_pointOfScheme_surjective W.W.toStack ⟨U, t, hsmooth, hS⟩
  ext q
  constructor
  · rintro ⟨p, rfl⟩
    obtain ⟨y, rfl⟩ := hsurj p
    exact ⟨y, hcomp y⟩
  · rintro ⟨y, rfl⟩
    exact ⟨_, (hcomp y).symm⟩

end HodgeAtoms.Stack
