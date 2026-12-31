module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.DeRham.ComplexCoefficients
public import SymplecticGeometry.Geometry.Manifold.DeRham.Hodge.Complex
public import TauCeti.Geometry.Symplectic.Manifold.Kahler
public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Metric
import TauCeti.Topology.Algebra.Module.Alternating.TopDegree
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_classChild1.api

@[expose] public section

open Bundle MeasureTheory
open scoped Manifold ContDiff TensorProduct TauCeti.ComplexManifold RealInnerProductSpace

namespace HodgeAtoms

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
  [T2Space X] [SecondCountableTopology X] [CompactSpace X]

/-- Every class in a de Rham Hodge component has a closed harmonic representative of that type. -/
@[blueprint "kahler_hodge_class_harmonic_representative"]
theorem kahlerHodgeClassHarmonicRepresentative
    (σ : TauCeti.SmoothTwoForm 𝓘(ℝ, E) X)
    (hσ : σ.IsKahler (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E X)) (p q : ℤ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) :
    let cohom := HodgeAtoms.deRhamClass (E := E) X
    let k := p.toNat + q.toNat
    let Hp := cohom.2 p.toNat q.toNat
    let T := (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E X).typeForms
      (F := ℂ) p.toNat q.toNat
    letI : RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x) :=
      ⟨hσ.compatible.metric.toRiemannianMetric⟩
    letI : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E
        (fun x : X => TangentSpace 𝓘(ℝ, E) x) := inferInstance
    ∀ x : Hp, ∃ α : TauCeti.complexClosedForms 𝓘(ℝ, E) X k,
      α.1 ∈ T ∧
      α.1 ∈ (if hk : k ≤ 2 * Module.finrank ℂ E then
        SymplecticGeometry.complexHarmonicForms
          (TauCeti.complexManifoldOrientation E X) (Nat.add_sub_of_le hk)
      else ⊥) ∧
      cohom.1 k α = x.1 := by
  intro _ _ _ _ x
  letI : RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x) :=
    ⟨hσ.compatible.metric.toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E
      (fun x : X => TangentSpace 𝓘(ℝ, E) x) := inferInstance
  by_cases hk : p.toNat + q.toNat ≤ 2 * Module.finrank ℂ E
  · have hkl : p.toNat + q.toNat + (2 * Module.finrank ℂ E - (p.toNat + q.toNat)) =
        2 * Module.finrank ℂ E := Nat.add_sub_of_le hk
    have hg : ∀ y (v w : TangentSpace 𝓘(ℝ, E) y),
        ⟪v, w⟫ = σ.eval₂ y v
          ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E X) y w) :=
      hσ.compatible.inner_eq_eval₂
    have hx : x.1 ∈ Submodule.map (HodgeAtoms.complexDeRhamComparison 𝓘(ℝ, E) X
          (p.toNat + q.toNat))
        (TauCeti.complexDeRhamCohomology.hodgePiece
          (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E X)
          (p.toNat + q.toNat) p.toNat q.toNat) := by
      have hx0 := x.2
      change x.1 ∈ (HodgeAtoms.deRhamClass (E := E) X).2 p.toNat q.toNat at hx0
      rwa [HodgeAtoms.deRhamClass_snd_eq_map_hodgePiece] at hx0
    obtain ⟨c, hc, hcx⟩ := hx
    rw [TauCeti.complexDeRhamCohomology.hodgePiece_eq_map_complexHarmonicForms
      (TauCeti.complexManifoldOrientation E X)
      TauCeti.SmoothAlmostComplexStructure.isIntegrable_ofComplexManifold
      hσ.isClosed hg hkl p.toNat q.toNat] at hc
    obtain ⟨hh, hhr, rfl⟩ := hc
    obtain ⟨ψ, hψ⟩ := hhr
    simp only [Submodule.coe_subtype] at hψ
    refine ⟨⟨hh.1, SymplecticGeometry.complexHarmonicForms_le_complexClosedForms
      (TauCeti.complexManifoldOrientation E X) hkl hh.2⟩, ?_, ?_, ?_⟩
    · rw [TauCeti.SmoothAlmostComplexStructure.mem_typeForms, ← hψ]
      exact TauCeti.SmoothAlmostComplexStructure.isOfType_typeProjection
        (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E X) rfl ψ
    · rw [dite_eq_left hk]
      exact hh.2
    · show (HodgeAtoms.deRhamClass (E := E) X).1 (p.toNat + q.toNat)
          ⟨hh.1, SymplecticGeometry.complexHarmonicForms_le_complexClosedForms
            (TauCeti.complexManifoldOrientation E X) hkl hh.2⟩ = x.1
      rw [SymplecticGeometry.complexHarmonicForms.toComplexDeRhamCohomology_apply] at hcx
      rw [HodgeAtoms.deRhamClass_fst_eq_deRhamClassMap, HodgeAtoms.deRhamClassMap_eq]
      change HodgeAtoms.complexDeRhamComparison 𝓘(ℝ, E) X (p.toNat + q.toNat)
        (TauCeti.complexDeRhamCohomology.mk 𝓘(ℝ, E) (p.toNat + q.toNat)
          ⟨hh.1, SymplecticGeometry.complexHarmonicForms_le_complexClosedForms
            (TauCeti.complexManifoldOrientation E X) hkl hh.2⟩) = x.1
      exact hcx
  · have hform0 : ∀ φ : TauCeti.SmoothForm 𝓘(ℝ, E) X ℂ (p.toNat + q.toNat), φ = 0 := by
      intro φ
      apply Subtype.ext
      funext y
      apply ContinuousAlternatingMap.eq_zero_of_finrank_lt
      show Module.finrank ℝ E < Fintype.card (Fin (p.toNat + q.toNat))
      rw [finrank_real_of_complex, Fintype.card_fin]
      omega
    have hx0 : x.1 = 0 := by
      have hx : x.1 ∈ Submodule.map (HodgeAtoms.complexDeRhamComparison 𝓘(ℝ, E) X
            (p.toNat + q.toNat))
          (TauCeti.complexDeRhamCohomology.hodgePiece
            (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E X)
            (p.toNat + q.toNat) p.toNat q.toNat) := by
        have hx0 := x.2
        change x.1 ∈ (HodgeAtoms.deRhamClass (E := E) X).2 p.toNat q.toNat at hx0
        rwa [HodgeAtoms.deRhamClass_snd_eq_map_hodgePiece] at hx0
      obtain ⟨c, hc, hcx⟩ := hx
      obtain ⟨φ, -, rfl⟩ := (TauCeti.complexDeRhamCohomology.mem_hodgePiece_iff
        (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E X) rfl c).1 hc
      have hφ0 : φ = 0 := Subtype.ext (hform0 φ.1)
      rw [hφ0] at hcx
      rw [← hcx]
      simp only [map_zero]
      rfl
    refine ⟨0, zero_mem _, ?_, ?_⟩
    · rw [dite_eq_right hk]
      exact Submodule.zero_mem _
    · rw [hx0]
      exact map_zero _

end HodgeAtoms
