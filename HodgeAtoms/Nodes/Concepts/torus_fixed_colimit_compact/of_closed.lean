module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.«5acaf1165906981cb1c4d238»
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps_public.toOriginalOver
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.is_algebraic_stack
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map_injective
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_immersion_points_closed
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Maps.Basic

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

/-- If evaluation from the reparametrized fixed stack to a quasi-compact stack is a closed
immersion, the reparametrized fixed stack is quasi-compact. -/
theorem torusFixedColimit_compact_of_closed
    {S : Scheme.{u}} {T : Grp (Over S)} (hT : IsSplitTorusOver T)
    (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (hQC : IsCompact (Set.univ :
      Set (Stack.StackPoints (Stack.StackOver.ofSlice X.val X.property.1 X.property.2).X))) :
    letI := (torusReparametrizations_isFiltered hT).1
    ∀ R : ReparametrizedHomotopyFixedData X A,
    Stack.IsClosedImmersion R.toOriginalOver.left →
    IsCompact (Set.univ : Set (Stack.StackPoints R.stackOver.X)) := by
  let _ := (torusReparametrizations_isFiltered hT).1
  intro R hi
  have hfEq : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (Stack.schemeStack T) R.stackOver.X) (s : T),
      Stack.stackPointsMap R.toOriginalOver.left
          (Stack.dmFiniteTypeProperStacks.pointOfScheme R.stackOver.X T t s) =
        Stack.dmFiniteTypeProperStacks.pointOfScheme
          (Stack.StackOver.ofSlice X.val X.property.1 X.property.2).X T
          (Pseudofunctor.StrongTrans.vcomp t R.toOriginalOver.left) s :=
    fun T t s => Stack.stackPointsMap_ofScheme_comp t R.toOriginalOver.left s
  have hClosed : @IsClosedMap _ _
      (Stack.dmFiniteTypeProperStacks.pointsTopology R.stackOver.X)
      (Stack.dmFiniteTypeProperStacks.pointsTopology
        (Stack.StackOver.ofSlice X.val X.property.1 X.property.2).X)
      (Stack.stackPointsMap R.toOriginalOver.left) :=
    Stack.IsClosedImmersion.isClosedMap_points R.toOriginalOver.left hi _ hfEq
  have hCont : @Continuous _ _
      (Stack.dmFiniteTypeProperStacks.pointsTopology R.stackOver.X)
      (Stack.dmFiniteTypeProperStacks.pointsTopology
        (Stack.StackOver.ofSlice X.val X.property.1 X.property.2).X)
      (Stack.stackPointsMap R.toOriginalOver.left) := by
    obtain ⟨f, hfcont, hfmk⟩ := Stack.stackPoints_map_continuous R.toOriginalOver.left
    have hfeq : f = Stack.stackPointsMap R.toOriginalOver.left := by
      funext q
      induction q using Quot.ind with
      | mk a =>
        obtain ⟨S, hS, x⟩ := a
        rw [hfmk ⟨S, hS, x⟩, Stack.stackPointsMap_mk]
    subst hfeq
    exact hfcont
  have hInj : Function.Injective (Stack.stackPointsMap R.toOriginalOver.left) :=
    Stack.stackPointsMap_injective_of_fullyFaithful R.toOriginalOver.left (fun U => by
      haveI := (Stack.isClosedImmersion_fibrewise_fullyFaithful _ hi U).2
      haveI := (Stack.isClosedImmersion_fibrewise_fullyFaithful _ hi U).1
      exact { preimage := fun f => ((R.toOriginalOver.left.app ⟨op U⟩).toFunctor).preimage f })
  letI : TopologicalSpace (Stack.dmFiniteTypeProperStacks.points R.stackOver.X) :=
    Stack.dmFiniteTypeProperStacks.pointsTopology R.stackOver.X
  letI : TopologicalSpace (Stack.dmFiniteTypeProperStacks.points
      (Stack.StackOver.ofSlice X.val X.property.1 X.property.2).X) :=
    Stack.dmFiniteTypeProperStacks.pointsTopology _
  have hembed := Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    hCont hInj hClosed
  have hpre : @IsCompact _ (Stack.dmFiniteTypeProperStacks.pointsTopology R.stackOver.X)
      (Stack.stackPointsMap R.toOriginalOver.left ⁻¹' Set.univ) :=
    hembed.isCompact_preimage hQC
  rw [Set.preimage_univ] at hpre
  change @IsCompact _ (Stack.dmFiniteTypeProperStacks.pointsTopology R.stackOver.X) Set.univ
  exact hpre

end HodgeAtoms
