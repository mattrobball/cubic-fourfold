module

public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.closed_substack_point_generic_of_atlas_closure
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.exists_integral_closed_substack

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "pt" K:max => Spec (CommRingCat.of K)
local notation "M" => Pseudofunctor.CoGrothendieck.map
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open IntegralSubstack

theorem contact_point_closure {S : Scheme.{0}} (X : StackOver S)
    (hX : IsSeparatedDMFiniteType X) (ξ : StackPoints X.X) :
    ∃ (V : IntegralClosedSubstack X) (U : Scheme.{0})
      (a : StackInGroupoids.Hom (schemeStack U) V.W.toStack),
      IsRepresentableWith (HoldsViaSome @Etale) a ∧
      IsRepresentableWith (HoldsViaSome @Surjective) a ∧
      closure {ξ} = Set.range (StackPoints.ofScheme
        (a.vcomp (ClosedSubstack.inclusionOver X V.W).left)) := by
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) := dmFiniteTypeProperStacks.pointsTopology X.X
  obtain ⟨V, hW⟩ := exists_integralClosedSubstack_of_isClosed_of_isIrreducible
    X hX (show Set (StackPoints X.X) from closure {ξ}) isClosed_closure isIrreducible_singleton.closure
  obtain ⟨U, a, ha, hs⟩ := V.etaleAtlas_exists
  refine ⟨V, U, a, ha, hs, ?_⟩
  let W := V.W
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
  have hrange : Set.range (StackPoints.ofScheme (a.vcomp (W.inclusionOver X).left)) =
      Set.range i := by
    ext y
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨StackPoints.ofScheme a u, hcomp u⟩
    · rintro ⟨w, rfl⟩
      obtain ⟨u, rfl⟩ := hsurj w
      exact ⟨u, (hcomp u).symm⟩
  rw [hrange]
  symm
  ext q
  constructor
  · rintro ⟨p, rfl⟩
    induction p using Quot.ind with
    | _ a => exact (hW ⟨a.S, a.isSpecOfField, a.x.obj⟩).mp a.x.property
  · intro hq
    induction q using Quot.ind with
    | _ a =>
      have hy : W.objects.prop ⟨op a.S⟩ a.x := (hW ⟨a.S, a.isSpecOfField, a.x⟩).mpr hq
      exact ⟨Quot.mk _ ⟨a.S, a.isSpecOfField, ⟨a.x, hy⟩⟩, rfl⟩

end HodgeAtoms.Stack
