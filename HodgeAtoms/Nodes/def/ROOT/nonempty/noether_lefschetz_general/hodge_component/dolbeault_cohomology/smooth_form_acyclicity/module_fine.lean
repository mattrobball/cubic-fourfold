module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.dolbeault_sheaf_complex
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.smooth_form_acyclicity.partition_lift
public import TauCeti.Topology.Sheaves.Fine

@[expose] public section

open CategoryTheory TopologicalSpace
open scoped Manifold ContDiff

universe u

/-- The degree-r sheaf of smooth forms of fixed type is fine. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.smooth_form_acyclicity.module_fine"]
theorem HodgeAtoms.dolbeaultSheafComplex_smoothFormFine
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Y : Type u) [TopologicalSpace Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ, E) ω Y] [T2Space Y] [SecondCountableTopology Y]
    (p r : ℕ) :
    TopCat.Sheaf.IsFine ((HodgeAtoms.dolbeaultSheafComplex (E := E) Y p).X r) := by
  rw [TopCat.Sheaf.isFine_iff]
  intro ι U hU
  letI : IsManifold 𝓘(ℝ, E) ∞ Y :=
    IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, E) ∞ Y)
  letI : LocallyCompactSpace Y := ChartedSpace.locallyCompactSpace E Y
  have hCov : (Set.univ : Set Y) ⊆ ⋃ i, (U i : Set Y) := by
    intro y hy
    have hy' : y ∈ (⨆ i, U i : Opens Y) := by simp [hU]
    simpa using hy'
  obtain ⟨ρ, hρ⟩ :
      ∃ ρ : SmoothPartitionOfUnity ι 𝓘(ℝ, E) Y,
        ρ.IsSubordinate (fun i => (U i : Set Y)) := by
    exact SmoothPartitionOfUnity.exists_isSubordinate
      (𝓘(ℝ, E)) isClosed_univ (fun i => (U i : Set Y))
      (fun i => (U i).2) hCov
  obtain ⟨η, hη, _⟩ := HodgeAtoms.dolbeaultSheafComplex_smoothPartitionLift
    (E := E) Y p r U ρ hρ
  exact ⟨η, hη⟩

end
