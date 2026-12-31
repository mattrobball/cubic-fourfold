module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Complex
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Basic
public import Mathlib.Geometry.Manifold.Immersion
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hodge_decomposition.dolbeault_clause
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_decomposition.kahler_metric.immersion_pullback_kahler_metric

@[expose] public section

open scoped Manifold ContDiff
open TauCeti

namespace HodgeAtoms

/-- Projective specialization of the Kähler Dolbeault clause: that clause assumes a Kähler
form supplied; here a holomorphic immersion into complex projective space produces one by
pullback of the Fubini–Study form, so the Dolbeault comparison `H^{p,q}(Y)` to Dolbeault
cohomology holds. No closed-embedding assumption is needed. -/
theorem hodgeDecompositionDolbeaultClauseOfProjective
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [FiniteDimensional ℝ E]
    (Y : Type) [TopologicalSpace Y] [T2Space Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ, E) ω Y] [instR : IsManifold 𝓘(ℝ, E) ∞ Y] [CompactSpace Y]
    (hproj : ∃ n : ℕ, ∃ f : Y → TauCeti.ComplexProjectiveSpace n,
      MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, Fin n → ℂ) f ∧
        Manifold.IsImmersion 𝓘(ℂ, E) 𝓘(ℂ, Fin n → ℂ) ω f)
    (p q : ℕ) :
    ∃ e : (HodgeAtoms.deRhamClass (E := E) Y).2 p q ≃ₗ[ℂ]
        TauCeti.dolbeaultCohomology E Y ℂ p q,
      ∀ (φ : complexClosedForms 𝓘(ℝ, E) Y (p + q))
        (hφ : φ.val ∈ (SmoothAlmostComplexStructure.ofComplexManifold E Y).typeForms (F := ℂ) p q),
        ∃ (hDolbeault : (⟨φ.val, hφ⟩ :
              (SmoothAlmostComplexStructure.ofComplexManifold E Y).typeForms (F := ℂ) p q) ∈
            Dolbeault.closedForms E Y ℂ p q)
          (hHodge : complexDeRhamComparison 𝓘(ℝ, E) Y (p + q)
              (complexDeRhamCohomology.mk 𝓘(ℝ, E) (p + q) φ) ∈
            (HodgeAtoms.deRhamClass (E := E) Y).2 p q),
          e ⟨complexDeRhamComparison 𝓘(ℝ, E) Y (p + q)
              (complexDeRhamCohomology.mk 𝓘(ℝ, E) (p + q) φ), hHodge⟩ =
            TauCeti.dolbeaultCohomology.mk p q ⟨⟨φ.val, hφ⟩, hDolbeault⟩ := by
  have hR : instR = TauCeti.ComplexManifold.isManifold_real (n := ∞) (E := E) (X := Y) :=
    Subsingleton.elim _ _
  subst hR
  have : IsManifold 𝓘(ℝ, E) ∞ Y :=
    TauCeti.ComplexManifold.isManifold_real (n := ∞) (E := E) (X := Y)
  obtain ⟨n, f, hf, himm⟩ := hproj
  obtain ⟨σ, hσ⟩ := immersionPullbackKahlerMetric (E := E) Y n f hf himm
  exact hodgeDecompositionDolbeaultClause (E := E) Y σ hσ p q

end HodgeAtoms
