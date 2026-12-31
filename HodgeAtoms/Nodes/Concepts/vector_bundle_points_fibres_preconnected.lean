module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public import Mathlib.Topology.Connected.Basic
import HodgeAtoms.Nodes.Concepts.vector_bundle_points_fibres_preconnected.vector_bundle_points_fibre_zero_lift
import HodgeAtoms.Nodes.Concepts.vector_bundle_points_fibres_preconnected.vector_bundle_points_fibre_line_join
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.points_map_continuous

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Every fibre of the map on point spaces induced by the projection of an algebraic vector bundle
over a Deligne–Mumford stack is preconnected. -/
@[blueprint "vector_bundle_points_fibres_preconnected"]
theorem vectorBundle_pointsMap_preimage_isPreconnected
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X) {r : ℕ}
    (M : StackFiniteLocallyFreeModule X)
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X hX r M)
    (x : dmFiniteTypeProperStacks.points X) :
    @IsPreconnected _ (dmFiniteTypeProperStacks.pointsTopology V.total)
      ((Classical.choose (points_map_continuous V.proj)) ⁻¹' {x}) := by
  classical
  letI : TopologicalSpace (StackPoints V.total) :=
    dmFiniteTypeProperStacks.pointsTopology V.total
  let f := Classical.choose (points_map_continuous V.proj)
  let z := Classical.choose (points_map_continuous V.zero) x
  have hz : f z = x := vectorBundle_pointsMap_zero_section_lifts hX M V x
  let I := {y : StackPoints V.total // f y = x}
  have hpaths : ∀ i : I,
      ∃ (T : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack T) V.total)
        (a b : T),
        PreconnectedSpace T ∧
        Continuous (StackPoints.ofScheme p) ∧
        StackPoints.ofScheme p a = i.1 ∧
        StackPoints.ofScheme p b = z ∧
        ∀ t : T, f (StackPoints.ofScheme p t) = x := by
    intro i
    rcases vectorBundle_pointsMap_fibre_line_join hX M V x i.1 i.2 with
      ⟨T, p, a, b, hT, hcont, hya, hyz, hbase⟩
    refine ⟨T, p, a, b, hT, hcont, hya, hyz, ?_⟩
    intro t
    have h1 : f (StackPoints.ofScheme p t) = f z := by
      dsimp [f, z]
      exact hbase t
    exact h1.trans hz
  choose T p a b hT hcont hya hyz hbase using hpaths
  let S : I → Set (StackPoints V.total) := fun i => Set.range (StackPoints.ofScheme (p i))
  have hpre : ∀ i : I, IsPreconnected (S i) := by
    intro i
    letI := hT i
    simpa [S] using isPreconnected_range (hcont i)
  have hcommon : ∀ i : I, z ∈ S i := by
    intro i
    exact ⟨b i, hyz i⟩
  have hsubset : ∀ i : I, S i ⊆ f ⁻¹' ({x} : Set (dmFiniteTypeProperStacks.points X)) := by
    intro i q hq
    rcases hq with ⟨t, rfl⟩
    exact hbase i t
  let C : Set (Set (StackPoints V.total)) := Set.range S
  have hcommonC : ∀ s ∈ C, z ∈ s := by
    intro s hs
    rcases hs with ⟨i, rfl⟩
    exact hcommon i
  have hpreC : ∀ s ∈ C, IsPreconnected s := by
    intro s hs
    rcases hs with ⟨i, rfl⟩
    exact hpre i
  have hunion : ⋃₀ C =
      f ⁻¹' ({x} : Set (dmFiniteTypeProperStacks.points X)) := by
    ext q
    constructor
    · intro hq
      rcases Set.mem_sUnion.mp hq with ⟨s, hs, hqs⟩
      rcases hs with ⟨i, rfl⟩
      exact hsubset i hqs
    · intro hq
      apply Set.mem_sUnion.mpr
      refine ⟨S ⟨q, hq⟩, ⟨⟨q, hq⟩, rfl⟩, ?_⟩
      exact ⟨a ⟨q, hq⟩, hya ⟨q, hq⟩⟩
  have hpreUnion : @IsPreconnected _ (dmFiniteTypeProperStacks.pointsTopology V.total)
      (⋃₀ C) :=
    @isPreconnected_sUnion _ (dmFiniteTypeProperStacks.pointsTopology V.total)
      z C hcommonC hpreC
  rw [← hunion]
  exact hpreUnion

end HodgeAtoms.Stack
