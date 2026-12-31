module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.complex_conjugation
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.compact_finiteness
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Basic

import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hodge_decomposition.conjugation_symmetry.de_rham_class_conj.integration_conjugation
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hodge_decomposition.conjugation_symmetry.hodge_image_of_class_conj
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.api

@[expose] public section

open scoped Manifold ContDiff

/-- Complex conjugation exchanges the Hodge components of bidegrees `(p,q)` and `(q,p)`.

`Y` is a compact complex manifold modelled on a finite-dimensional complex normed space `E` and
admitting a holomorphic closed embedding into a complex projective space.
-/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hodge_component.hodge_decomposition.conjugation_symmetry"]
theorem HodgeAtoms.conjugationSymmetry
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [FiniteDimensional ℝ E]
    (Y : Type) [TopologicalSpace Y] [T2Space Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ, E) ω Y] [IsManifold 𝓘(ℝ, E) ∞ Y] [CompactSpace Y]
    (p q : ℕ)
    (hproj : ∃ n : ℕ, ∃ f : Y → TauCeti.ComplexProjectiveSpace n,
      MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, Fin n → ℂ) f ∧
        Manifold.IsImmersion 𝓘(ℂ, E) 𝓘(ℂ, Fin n → ℂ) ω f ∧
        Topology.IsClosedEmbedding f) :
    let k := p + q
    let hfinite : ∀ n : ℕ,
      FiniteDimensional ℚ
        ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj
          (ModuleCat.of ℚ (ULift.{0} ℚ))).obj (TopCat.of Y)).homology n) := fun n => by
      letI : T2Space Y := hproj.choose_spec.choose_spec.2.2.toIsEmbedding.t2Space
      exact HodgeAtoms.finiteDimensional_singularHomology_of_compactManifold
        (𝓘(ℝ, E)) n Y
    let c := (HodgeAtoms.complexConjugation (TopCat.of Y) hfinite k).1
    let cochainIso := (HodgeAtoms.singularCochainULiftIso ℂ (TopCat.of Y)).1
    let coefficientIso :=
      (HomologicalComplex.homologyFunctor _ _ k).mapIso cochainIso.symm
    Submodule.map c
        (Submodule.map coefficientIso.hom.hom
          ((HodgeAtoms.deRhamClass (E := E) Y).2 p q)) =
      Submodule.map (σ₁₂ := RingHom.id ℂ) coefficientIso.hom.hom
        ((show q + p = k from by dsimp [k]; exact Nat.add_comm q p) ▸
          ((HodgeAtoms.deRhamClass (E := E) Y).2 q p)) := by
  intro k hfinite c cochainIso coefficientIso
  have hInv : Function.Involutive c :=
    (HodgeAtoms.complexConjugation (TopCat.of Y) hfinite k).property.2.2.1
  obtain ⟨n₀, f₀, hf₀, himm₀, he₀⟩ := hproj
  have hSmooth : Manifold.IsSmoothEmbedding 𝓘(ℂ, E) 𝓘(ℂ, Fin n₀ → ℂ) ω f₀ :=
    ⟨himm₀, he₀.isEmbedding⟩
  -- The class hypothesis is stated on TauCeti's closed forms; feed it the native conjugation
  -- statement directly (going through the project's `closedForms` costs a minute of unfolding).
  simp only [HodgeAtoms.deRhamClass_snd_eq_map_hodgePiece]
  have hmkconj : ∀ φ ψ : TauCeti.complexClosedForms 𝓘(ℝ, E) Y k,
      (∀ (y : Y) (v : Fin k → TangentSpace 𝓘(ℝ, E) y),
        (ψ.1.1 y) v = starRingEnd ℂ ((φ.1.1 y) v)) →
      c (coefficientIso.hom.hom ((HodgeAtoms.complexDeRhamComparison 𝓘(ℝ, E) Y k)
          (TauCeti.complexDeRhamCohomology.mk 𝓘(ℝ, E) k φ))) =
        coefficientIso.hom.hom ((HodgeAtoms.complexDeRhamComparison 𝓘(ℝ, E) Y k)
          (TauCeti.complexDeRhamCohomology.mk 𝓘(ℝ, E) k ψ)) := by
    intro φ ψ hψ
    have hab : TauCeti.complexClosedForms.conj 𝓘(ℝ, E) φ = ψ := by
      apply Subtype.ext
      apply Subtype.ext
      funext y
      apply ContinuousAlternatingMap.ext
      intro v
      rw [TauCeti.complexClosedForms.coe_conj, TauCeti.SmoothForm.coe_mapCoeff,
        TauCeti.RoughForm.mapCoeff_apply]
      exact (hψ y v).symm
    have hmk := TauCeti.complexDeRhamCohomology.conj_mk 𝓘(ℝ, E) k φ
    exact (HodgeAtoms.integrationComparisonULift_conj Y hfinite k _).trans
      (congrArg (fun z => coefficientIso.hom.hom
          ((HodgeAtoms.complexDeRhamComparison 𝓘(ℝ, E) Y k) z))
        (hmk.trans (congrArg (TauCeti.complexDeRhamCohomology.mk 𝓘(ℝ, E) k) hab)))
  exact HodgeAtoms.conjugateHodgeComponents_of_class_eq (E := E) Y p q
    coefficientIso.hom.hom c hInv
    (fun φ ψ hψ => hmkconj φ ψ hψ)
