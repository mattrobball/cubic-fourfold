module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Basic
public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.Data.Finset.NatAntidiagonal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_decomposition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_decomposition.kahler_metric.immersion_pullback_kahler_metric

/-!
# Hodge decomposition direct sum for closed smooth forms

For a compact complex manifold `Y` admitting a holomorphic immersion into a complex projective
space that is a closed topological embedding, the complex singular cohomology `H^k(Y;ℂ)` is the internal direct sum of the
Hodge components `H^{p,q}(Y)` defined by the node `de_rham_class` as images of closed smooth
forms of type `(p,q)` under the de Rham class map.
-/

@[expose] public section

open scoped Manifold ContDiff

/-- Hodge direct sum: `H^k(Y;ℂ)` is the internal direct sum of `H^{p,q}(Y)` over `p + q = k`.

`Y` is a compact complex manifold modelled on a finite-dimensional complex normed space `E` with
holomorphic immersion into some `TauCeti.ComplexProjectiveSpace n`, for a natural number `n`,
that is a closed topological embedding.
-/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hodge_component.hodge_decomposition.direct_sum"]
theorem HodgeAtoms.hodgeDecompositionDirectSum
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [FiniteDimensional ℝ E]
    (Y : Type) [TopologicalSpace Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ, E) ω Y] [IsManifold 𝓘(ℝ, E) ∞ Y] [CompactSpace Y]
    (k : ℕ)
    (hproj : ∃ n : ℕ, ∃ f : Y → TauCeti.ComplexProjectiveSpace n,
      MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, Fin n → ℂ) f ∧
        Manifold.IsImmersion 𝓘(ℂ, E) 𝓘(ℂ, Fin n → ℂ) ω f ∧
        Topology.IsClosedEmbedding f) :
    letI : T2Space Y := hproj.choose_spec.choose_spec.2.2.isEmbedding.t2Space
    DirectSum.IsInternal
      (fun i : ↥(Finset.antidiagonal k) =>
        (Finset.mem_antidiagonal.mp i.property) ▸
          (HodgeAtoms.deRhamClass (E := E) Y).2 i.val.1 i.val.2) := by
  obtain ⟨n, f, hf, himm, hclosed⟩ := hproj
  have : T2Space Y := Topology.IsEmbedding.t2Space hclosed.isEmbedding
  have : SecondCountableTopology (TauCeti.ComplexProjectiveSpace n) :=
    Topology.IsOpenQuotientMap.secondCountableTopology
      (TauCeti.ComplexProjectiveSpace.isOpenQuotientMap_mk n)
  have : SecondCountableTopology Y :=
    Topology.IsEmbedding.secondCountableTopology hclosed.isEmbedding
  obtain ⟨σ, hσ⟩ := HodgeAtoms.immersionPullbackKahlerMetric (E := E) Y n f hf himm
  exact HodgeAtoms.kahlerCohomologyHodgeDecomposition (E := E) σ hσ k
