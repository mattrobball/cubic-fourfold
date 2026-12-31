module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.UrysohnsLemma

@[expose] public section

universe u

namespace HodgeAtoms

/-- A compact second-countable Hausdorff manifold admits a finite family of charts and
continuous functions supported in the chart domains, with at least one function nonzero
at each point. -/
@[blueprint "finite_chart_partition"]
theorem exists_finite_chart_partition
    {d : ℕ} (T : Type u) [TopologicalSpace T] [T2Space T] [CompactSpace T]
    [SecondCountableTopology T]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) T] :
    ∃ k : ℕ,
      ∃ charts : Fin k → OpenPartialHomeomorph T (EuclideanSpace ℝ (Fin d)),
      ∃ weights : Fin k → ContinuousMap T ℝ,
        (∀ i, tsupport (weights i) ⊆ (charts i).source) ∧
          ∀ x : T, ∃ i, weights i x ≠ 0 := by
  classical
  let H := EuclideanSpace ℝ (Fin d)
  have bump :
      ∀ x : T,
        ∃ (c : OpenPartialHomeomorph T H) (w : ContinuousMap T ℝ),
          tsupport w ⊆ c.source ∧ w x ≠ 0 := by
    intro x
    obtain ⟨w, hwOne, -, hwSupp, -⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen
        (isCompact_singleton (x := x)) (chartAt H x).open_source
        (Set.singleton_subset_iff.mpr (mem_chart_source H x))
    refine ⟨chartAt H x, w, hwSupp, ?_⟩
    have hwx : w x = 1 := hwOne rfl
    rw [hwx]
    exact one_ne_zero
  choose c w h using bump
  let U : T → Set T := fun x => Function.support (w x : T → ℝ)
  have hOpen : ∀ x, IsOpen (U x) := fun x => (w x).continuous.isOpen_support
  have hCover : (Set.univ : Set T) ⊆ ⋃ x, U x := by
    intro y _
    refine Set.mem_iUnion.mpr ⟨y, ?_⟩
    simpa [U, Function.mem_support] using (h y).2
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hOpen hCover
  refine ⟨s.toList.length, fun i => c (s.toList.get i), fun i => w (s.toList.get i), ?_, ?_⟩
  · exact fun i => (h (s.toList.get i)).1
  · intro x
    have hx : x ∈ ⋃ i ∈ s, U i := hs (Set.mem_univ x)
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr hy)
    refine ⟨i, ?_⟩
    simpa [U, Function.mem_support] using hxy

end HodgeAtoms
