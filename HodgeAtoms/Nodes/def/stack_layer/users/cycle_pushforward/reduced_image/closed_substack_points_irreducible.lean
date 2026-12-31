module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_embedding
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The point space of the closed substack `W` of `Y` cut out by a closed irreducible `T` is
irreducible. -/
@[blueprint "reduced_image.closed_substack_points_irreducible"]
theorem closedSubstack_points_irreducible {B : Scheme.{u}} (Y : StackOver B)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (T : Set (dmFiniteTypeProperStacks.points Y.X))
    (hTclosed : @IsClosed _ (dmFiniteTypeProperStacks.pointsTopology Y.X) T)
    (hTirr : @IsIrreducible _ (dmFiniteTypeProperStacks.pointsTopology Y.X) T)
    (W : ClosedSubstack Y.X)
    (hW : ∀ a : StackFieldPoint Y.X.toSchPseudofunctor,
      W.objects.prop ⟨op a.S⟩ a.x ↔
        (show dmFiniteTypeProperStacks.points Y.X from
          Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∈ T) :
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology W.toStack
    IrreducibleSpace (dmFiniteTypeProperStacks.points W.toStack) := by
  have _ := And.intro hY hTclosed
  let : TopologicalSpace (dmFiniteTypeProperStacks.points W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology W.toStack
  let : TopologicalSpace (dmFiniteTypeProperStacks.points Y.X) :=
    dmFiniteTypeProperStacks.pointsTopology Y.X
  obtain ⟨ι, hι, hι_mk⟩ := ClosedSubstack.exists_isClosedEmbedding_points W
  have hrange : Set.range ι = T := by
    ext q
    constructor
    · rintro ⟨p, rfl⟩
      induction p using Quot.ind with
      | _ a =>
        have hmk := hι_mk ⟨a.S, a.isSpecOfField, a.x⟩
        rw [hmk]
        exact (hW ⟨a.S, a.isSpecOfField, a.x.obj⟩).mp a.x.property
    · intro hq
      induction q using Quot.ind with
      | _ a =>
        have hy : W.objects.prop ⟨op a.S⟩ a.x := (hW ⟨a.S, a.isSpecOfField, a.x⟩).mpr hq
        refine ⟨Quot.mk _ ⟨a.S, a.isSpecOfField, ⟨a.x, hy⟩⟩, ?_⟩
        exact hι_mk ⟨a.S, a.isSpecOfField, ⟨a.x, hy⟩⟩
  refine
    { toPreirreducibleSpace := ⟨fun U V hU hV ⟨p₁, _, hp₁⟩ ⟨p₂, _, hp₂⟩ => ?_⟩
      toNonempty := ?_ }
  · rw [hι.isEmbedding.isInducing.isOpen_iff] at hU hV
    obtain ⟨U', hU', rfl⟩ := hU
    obtain ⟨V', hV', rfl⟩ := hV
    have hTU : (T ∩ U').Nonempty := ⟨ι p₁, hrange ▸ ⟨p₁, rfl⟩, hp₁⟩
    have hTV : (T ∩ V').Nonempty := ⟨ι p₂, hrange ▸ ⟨p₂, rfl⟩, hp₂⟩
    obtain ⟨q, hqT, hqU, hqV⟩ := hTirr.isPreirreducible U' V' hU' hV' hTU hTV
    rw [← hrange] at hqT
    obtain ⟨p, rfl⟩ := hqT
    exact ⟨p, trivial, hqU, hqV⟩
  · obtain ⟨q, hq⟩ := hTirr.nonempty
    rw [← hrange] at hq
    obtain ⟨p, _⟩ := hq
    exact ⟨p⟩

end HodgeAtoms.Stack
