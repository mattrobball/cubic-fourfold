module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.complex_de_rham_comparison

@[expose] public section

open CategoryTheory
open scoped Manifold ContDiff

/-- A native closed form is its own native representative: itself has the same values and
gives the same class via the native de Rham projection followed by integration. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hodge_component.hodge_decomposition.conjugation_symmetry.de_rham_class_conj.native_representative"]
theorem HodgeAtoms.deRhamClassMap_hasNativeRepresentative
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (M : Type) [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (k : ℕ) (z : TauCeti.complexClosedForms 𝓘(ℝ, E) M k) :
    ∃ a : TauCeti.complexClosedForms 𝓘(ℝ, E) M k,
      (∀ x v, a.val.val x v = z.val.val x v) ∧
      HodgeAtoms.complexDeRhamComparison 𝓘(ℝ, E) M k
          (TauCeti.complexDeRhamCohomology.mk 𝓘(ℝ, E) k z) =
        HodgeAtoms.complexDeRhamComparison 𝓘(ℝ, E) M k
          (TauCeti.complexDeRhamCohomology.mk 𝓘(ℝ, E) k a) := by
  exact ⟨z, fun _ _ => rfl, rfl⟩
