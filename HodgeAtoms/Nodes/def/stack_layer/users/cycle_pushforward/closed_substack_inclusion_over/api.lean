module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import all HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_embedding
import TauCeti.Topology.KrullDimension.Basic

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A closed inclusion has finite scheme pullbacks, including over non-Noetherian bases. -/
@[blueprint "closed_substack_inclusion_over_finite"]
theorem ClosedSubstack.inclusionOver_finite {B : Scheme.{u}} (X : StackOver B)
    (Z : ClosedSubstack X.X) :
    IsRepresentableWith
      (fun {P : SchemePresheaf.{u}} {T : Scheme.{u}} (q : P ⟶ yoneda.obj T) =>
        ∃ (U : Scheme.{u}) (e : yoneda.obj U ≅ P), IsFinite (yoneda.preimage (e.hom ≫ q)))
      (Z.inclusionOver X).left := by
  have hc : IsClosedImmersion (X := Z.toStack) (Y := X.X) (Z.inclusionOver X).left :=
    Z.isClosedImmersion
  obtain ⟨h₁, h₂, h⟩ := (isClosedImmersion_iff_isRepresentableWith _).mp hc
  refine ⟨h₁, h₂, fun T t => ?_⟩
  obtain ⟨R, hR⟩ := h T t
  let U := hR.rep.pullback (𝟙 (yoneda.obj T))
  have pb : IsPullback (hR.rep.fst (𝟙 (yoneda.obj T)))
      (yoneda.map (hR.rep.snd (𝟙 (yoneda.obj T)))) R.toBase (𝟙 (yoneda.obj T)) :=
    hR.rep.isPullback (𝟙 (yoneda.obj T))
  let e : yoneda.obj U ≅ R.space :=
    pb.isoIsPullback R.space (yoneda.obj T) (IsPullback.id_horiz R.toBase)
  have he : e.hom ≫ R.toBase = yoneda.map (hR.rep.snd (𝟙 (yoneda.obj T))) :=
    pb.isoIsPullback_hom_snd R.space (yoneda.obj T) (IsPullback.id_horiz R.toBase)
  refine ⟨R, U, e, ?_⟩
  change IsFinite (yoneda.preimage (e.hom ≫ R.toBase))
  rw [he, yoneda.preimage_map]
  have : AlgebraicGeometry.IsClosedImmersion (hR.rep.snd (𝟙 (yoneda.obj T))) :=
    hR.property_snd (𝟙 (yoneda.obj T))
  infer_instance

/-- Lift a point through nested closed inclusions without changing its height. -/
@[blueprint "closed_substack_generic_point_lift_over"]
theorem ClosedSubstack.exists_point_over_of_le {B : Scheme.{u}} (X : StackOver B)
    {V Z : ClosedSubstack X.X} (hle : V ≤ Z) (x : StackPoints V.toStack) :
    ∃ y : StackPoints Z.toStack,
      stackPointsMap (Z.inclusionOver X).left y = stackPointsMap (V.inclusionOver X).left x ∧
      @Order.height _ (specializationPreorder (StackPoints Z.toStack)) y =
        @Order.height _ (specializationPreorder (StackPoints X.X))
          (stackPointsMap (V.inclusionOver X).left x) := by
  obtain ⟨ι, hι, hmk⟩ := Z.exists_isClosedEmbedding_points
  have he : (stackPointsMap (Z.inclusionOver X).left :
      StackPoints Z.toStack → StackPoints X.X) = ι := by
    funext y
    obtain ⟨a, rfl⟩ := Quot.exists_rep y
    exact (stackPointsMap_mk (X := Z.toStack) (Y := X.X)
      (Z.inclusionOver X).left a.S a.isSpecOfField a.x).trans (hmk a).symm
  obtain ⟨a, rfl⟩ := Quot.exists_rep x
  let b : StackFieldPoint Z.toStack.toSchPseudofunctor :=
    ⟨a.S, a.isSpecOfField, ⟨a.x.obj, ClosedSubstack.le_iff.mp hle _ _ a.x.property⟩⟩
  let y : StackPoints Z.toStack := Quot.mk _ b
  have hy : ι y = stackPointsMap (V.inclusionOver X).left (Quot.mk _ a) :=
    (hmk b).trans (stackPointsMap_mk (X := V.toStack) (Y := X.X)
      (V.inclusionOver X).left a.S a.isSpecOfField a.x).symm
  refine ⟨y, (congrFun he y).trans hy, ?_⟩
  have hι' : Topology.IsClosedEmbedding
      (show StackPoints Z.toStack → StackPoints X.X from ι) := hι
  exact (hι'.height_apply_eq_height y).symm.trans
    (congrArg (@Order.height _ (specializationPreorder (StackPoints X.X))) hy)

end HodgeAtoms.Stack
