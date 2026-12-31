module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.topological_compact_finiteness.topological_manifold_finite_embedding.product_of_weights_embedding
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.topological_compact_finiteness.topological_manifold_finite_embedding.finite_product_euclidean_homeomorph

@[expose] public section

universe u

namespace HodgeAtoms

/-- A finite family of continuous real weights whose nonzero sets cover the space gives a
Euclidean embedding when each nonzero set embeds into a finite-dimensional Euclidean space. -/
@[blueprint "embedding_from_chart_partition"]
theorem exists_embedding_of_finite_chart_partition
    {T : Type u} [TopologicalSpace T]
    (k : ℕ)
    (weights : Fin k → ContinuousMap T ℝ)
    (hcover : ∀ x : T, ∃ i, weights i x ≠ 0)
    {d : Fin k → ℕ}
    (localEmbeddings : (i : Fin k) → {x : T // weights i x ≠ 0} →
      EuclideanSpace ℝ (Fin (d i)))
    (hlocalEmbeddings : ∀ i, Topology.IsEmbedding (localEmbeddings i)) :
    ∃ n : ℕ, ∃ f : T → ULift.{u} (EuclideanSpace ℝ (Fin n)), Topology.IsEmbedding f := by
  classical
  let G : (i : Fin k) → T → ℝ × EuclideanSpace ℝ (Fin (d i)) := fun i x =>
    if hx : weights i x ≠ 0 then
      (weights i x, weights i x •
        (EuclideanSpace.equiv (ι := Fin (d i)) (𝕜 := ℝ)).symm
          (fun j : Fin (d i) => Real.arctan (localEmbeddings i ⟨x, hx⟩ j)))
    else (0, 0)
  let g : T → (i : Fin k) → ℝ × EuclideanSpace ℝ (Fin (d i)) := fun x i => G i x
  have hg : Topology.IsEmbedding g :=
    HodgeAtoms.isEmbedding_product_of_weights_embedding k weights hcover localEmbeddings
      hlocalEmbeddings
  -- Step B: identify the finite product of Euclidean spaces with one Euclidean space.
  obtain ⟨e⟩ := HodgeAtoms.exists_homeomorph_finite_product_euclidean k (d := d)
  refine ⟨k + ∑ i, d i, fun x => ULift.up (e (g x)), ?_⟩
  have h1 : Topology.IsEmbedding
      (fun y : (i : Fin k) → ℝ × EuclideanSpace ℝ (Fin (d i)) => ULift.up (e y)) :=
    (Homeomorph.ulift.symm.isEmbedding).comp e.isEmbedding
  exact h1.comp hg

end HodgeAtoms
