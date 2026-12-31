module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Complex
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Basic
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hodge_decomposition

/-!
# Complex dimension equality between smooth-form Hodge components and Dolbeault cohomology

An immediate corollary of `HodgeAtoms.hodgeDecomposition`: the smooth-form Hodge component
`H^{p,q}(Y)` has the same complex `finrank` as `TauCeti.dolbeaultCohomology E Y ℂ p q`.
-/

@[expose] public section

open scoped Manifold ContDiff

namespace HodgeAtoms

/-- The smooth-form Hodge component `H^{p,q}(Y)` has the same complex `finrank` as Tau Ceti's
Dolbeault cohomology `H^{p,q}_Dolb(Y)`. -/
@[blueprint "de_rham_class_dolbeault_finrank"]
theorem deRhamClass_dolbeault_finrank
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [FiniteDimensional ℝ E]
    (Y : Type) [TopologicalSpace Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ, E) ω Y] [IsManifold 𝓘(ℝ, E) ∞ Y] [CompactSpace Y]
    (hproj : ∃ n : ℕ, ∃ f : Y → TauCeti.ComplexProjectiveSpace n,
      MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, Fin n → ℂ) f ∧
        Manifold.IsImmersion 𝓘(ℂ, E) 𝓘(ℂ, Fin n → ℂ) ω f ∧
        Topology.IsClosedEmbedding f)
    (p q : ℕ) :
    letI : T2Space Y := hproj.choose_spec.choose_spec.2.2.isEmbedding.t2Space
    Module.finrank ℂ ((HodgeAtoms.deRhamClass (E := E) Y).2 p q) =
      Module.finrank ℂ (TauCeti.dolbeaultCohomology E Y ℂ p q) := by
  letI : T2Space Y := hproj.choose_spec.choose_spec.2.2.isEmbedding.t2Space
  obtain ⟨e, -⟩ := (HodgeAtoms.hodgeDecomposition (E := E) Y (p + q) hproj).2.1 p q rfl
  exact e.finrank_eq

end HodgeAtoms
