module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hodge_decomposition.conjugation_symmetry
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Complex
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Basic
public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.Geometry.Manifold.Immersion
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hodge_decomposition.direct_sum
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hodge_decomposition.dolbeault_clause_of_projective
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.compact_finiteness
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.complex_conjugation
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison

@[expose] public section

open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Hodge decomposition of the complex cohomology of a compact complex projective manifold,
including the Dolbeault description and conjugation symmetry of its components. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hodge_component.hodge_decomposition"]
theorem hodgeDecomposition
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [FiniteDimensional ℝ E]
    (Y : Type) [TopologicalSpace Y] [T2Space Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ, E) ω Y] [IsManifold 𝓘(ℝ, E) ∞ Y] [CompactSpace Y]
    (k : ℕ)
    (hproj : ∃ n : ℕ, ∃ f : Y → TauCeti.ComplexProjectiveSpace n,
      MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, Fin n → ℂ) f ∧
        Manifold.IsImmersion 𝓘(ℂ, E) 𝓘(ℂ, Fin n → ℂ) ω f ∧
        Topology.IsClosedEmbedding f) :
    DirectSum.IsInternal
      (fun i : ↥(Finset.antidiagonal k) =>
        (Finset.mem_antidiagonal.mp i.property) ▸
          (HodgeAtoms.deRhamClass (E := E) Y).2 i.val.1 i.val.2) ∧
      (∀ p q : ℕ, p + q = k →
        ∃ e : (HodgeAtoms.deRhamClass (E := E) Y).2 p q ≃ₗ[ℂ]
          TauCeti.dolbeaultCohomology E Y ℂ p q,
        ∀ (φ : TauCeti.complexClosedForms 𝓘(ℝ, E) Y (p + q))
          (hφ : φ.val ∈ (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E Y).typeForms
            (F := ℂ) p q),
          ∃ (hDolbeault : (⟨φ.val, hφ⟩ :
                (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E Y).typeForms (F := ℂ) p q) ∈
              TauCeti.Dolbeault.closedForms E Y ℂ p q)
            (hHodge : complexDeRhamComparison 𝓘(ℝ, E) Y (p + q)
                (TauCeti.complexDeRhamCohomology.mk 𝓘(ℝ, E) (p + q) φ) ∈
              (HodgeAtoms.deRhamClass (E := E) Y).2 p q),
            e ⟨complexDeRhamComparison 𝓘(ℝ, E) Y (p + q)
                (TauCeti.complexDeRhamCohomology.mk 𝓘(ℝ, E) (p + q) φ), hHodge⟩ =
              TauCeti.dolbeaultCohomology.mk p q ⟨⟨φ.val, hφ⟩, hDolbeault⟩) ∧
      (∀ p q : ℕ,
        let degree := p + q
        let hfinite : ∀ n : ℕ,
          FiniteDimensional ℚ
            ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj
              (ModuleCat.of ℚ (ULift.{0} ℚ))).obj (TopCat.of Y)).homology n) := fun n => by
          letI : T2Space Y := hproj.choose_spec.choose_spec.2.2.toIsEmbedding.t2Space
          exact HodgeAtoms.finiteDimensional_singularHomology_of_compactManifold
            (𝓘(ℝ, E)) n Y
        let c := (HodgeAtoms.complexConjugation (TopCat.of Y) hfinite degree).1
        let cochainIso := (HodgeAtoms.singularCochainULiftIso ℂ (TopCat.of Y)).1
        let coefficientIso :=
          (HomologicalComplex.homologyFunctor _ _ degree).mapIso cochainIso.symm
        Submodule.map c
            (Submodule.map coefficientIso.hom.hom
              ((HodgeAtoms.deRhamClass (E := E) Y).2 p q)) =
          Submodule.map (σ₁₂ := RingHom.id ℂ) coefficientIso.hom.hom
            ((show q + p = degree from by dsimp [degree]; exact Nat.add_comm q p) ▸
              ((HodgeAtoms.deRhamClass (E := E) Y).2 q p))) := by
  -- Split with `refine` on the instantiated goal: a term-mode `And.intro` assigns its implicit
  -- arguments to the (very large) clauses, which costs about 25 s of elaboration.
  -- The Dolbeault clause needs only the projective immersion, not the closed embedding.
  have hprojImmersion : ∃ n : ℕ, ∃ f : Y → TauCeti.ComplexProjectiveSpace n,
      MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, Fin n → ℂ) f ∧
        Manifold.IsImmersion 𝓘(ℂ, E) 𝓘(ℂ, Fin n → ℂ) ω f := by
    obtain ⟨n, f, hf, himm, _⟩ := hproj
    exact ⟨n, f, hf, himm⟩
  refine ⟨?_, fun p q _ =>
    HodgeAtoms.hodgeDecompositionDolbeaultClauseOfProjective (E := E) Y hprojImmersion p q, ?_⟩
  · -- `direct_sum` states its pieces with the `T2Space` instance read off `hproj`; rewrite that
    -- instance to the ambient one before closing (matching them by unification costs minutes).
    have h := HodgeAtoms.hodgeDecompositionDirectSum (E := E) Y k hproj
    have e :
        (hproj.choose_spec.choose_spec.2.2.isEmbedding.t2Space : T2Space Y) = ‹T2Space Y› :=
      Subsingleton.elim _ _
    rw [e] at h
    exact h
  · intro p q
    rcases hproj with ⟨n, f, hf, himm, he⟩
    exact HodgeAtoms.conjugationSymmetry Y p q ⟨n, f, hf, himm, he⟩

end HodgeAtoms
