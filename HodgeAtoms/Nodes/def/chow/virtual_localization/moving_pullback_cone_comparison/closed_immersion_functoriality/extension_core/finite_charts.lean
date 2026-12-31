module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram
public import HodgeAtoms.Nodes.«def».chow.stack_points
public import HodgeAtoms.Nodes.«def».chow.stack_points_topology
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».chow.stack_points_topology.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.support_points
import Mathlib.Data.Fintype.EquivFin
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack

/-- Select a finite family of the given marked étale charts of a finite type stack,
retaining their indices even when they live in a larger universe. -/
theorem coneSpecialization_finiteCharts {k : Type} [Field k]
    {F : StackOver (Spec (CommRingCat.of k))} (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack F)
    {ι : Type*} (U : ι → Scheme.{0}) (t : ∀ i, StackInGroupoids.Hom (schemeStack (U i)) F.X)
    (et : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (t i))
    (cover : ∀ x : StackPoints F.X, ∃ i u, StackPoints.ofScheme (t i) u = x) :
    ∃ (n : ℕ) (j : Fin n → ι), ∀ x : StackPoints F.X,
      ∃ i u, StackPoints.ofScheme (t (j i)) u = x := by
  classical
  have hc : @CompactSpace _ (StackPoints.instTopologicalSpace F.X) := by
    obtain ⟨-, A, hqc, -⟩ :=
      (HodgeAtoms.Stack.dmFiniteTypeProperStacks_isFiniteTypeStack_iff F).1 hFT
    have hcompU : CompactSpace A.U :=
      QuasiCompact.compactSpace_of_compactSpace (F.atlasStr A)
    have h := (HodgeAtoms.Stack.points_atlas_and_space_agreement).2 A
    let f : A.U → dmFiniteTypeProperStacks.points F.X :=
      dmFiniteTypeProperStacks.pointOfScheme F.X A.U A.map
    have hfc : @Continuous _ _ inferInstance
        (dmFiniteTypeProperStacks.pointsTopology F.X) f := h.1
    have hfs : Function.Surjective f := h.2.2
    let _ : TopologicalSpace (dmFiniteTypeProperStacks.points F.X) :=
      dmFiniteTypeProperStacks.pointsTopology F.X
    have hcomp : IsCompact (Set.univ : Set (dmFiniteTypeProperStacks.points F.X)) := by
      have himg : IsCompact (f '' (Set.univ : Set A.U)) :=
        (isCompact_univ (X := A.U)).image hfc
      have hrange : f '' (Set.univ : Set A.U) = Set.univ := by
        rw [Set.image_univ]
        exact Set.range_eq_univ.mpr hfs
      rwa [hrange] at himg
    rw [← HodgeAtoms.Stack.dmFiniteTypeProperStacks_pointsTopology F.X]
    exact isCompact_univ_iff.mp hcomp
  let _ := StackPoints.instTopologicalSpace F.X
  let O := fun i => Set.range (StackPoints.ofScheme (t i))
  have hcov : Set.univ ⊆ ⋃ i, O i := fun x _ => Set.mem_iUnion.mpr (cover x)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover O (fun i => isOpen_range_ofScheme (t i) (et i)) hcov
  let e := Fintype.equivFin (↥s)
  refine ⟨_, fun i => (e.symm i).val, ?_⟩
  intro x
  obtain ⟨i, hi, u, hu⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  obtain ⟨j, hj⟩ := e.symm.surjective ⟨i, hi⟩
  refine ⟨j, ?_⟩
  change x ∈ O (e.symm j).val
  rw [hj]
  exact ⟨u, hu⟩

end HodgeAtoms.Stack
