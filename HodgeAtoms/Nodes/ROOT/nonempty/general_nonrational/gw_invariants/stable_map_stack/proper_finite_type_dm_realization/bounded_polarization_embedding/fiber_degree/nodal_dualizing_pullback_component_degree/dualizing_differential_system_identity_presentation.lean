module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.identity_dualizing_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.affine_lci_chart_presentation
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.RingHom.Smooth

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- An affine open of a smooth chart of a prestable family gives an affine lci presentation
of the identity chart of its source. -/
noncomputable abbrev identityDualizingChart_affinePresentationChoice
    {K : Type u} [Field K] {D : Scheme.{u}} {ρ : D ⟶ Spec (CommRingCat.of K)}
    [TauCeti.AlgebraicGeometry.PrestableFamily ρ] {W : Scheme.{u}} (e : W ⟶ D) [Etale e]
    (he : ∀ x : W, e x ∈ ρ.smoothLocus)
    {L : Type u} [CommRing L] [Algebra K L]
    (j : Spec (CommRingCat.of L) ⟶ W) [IsOpenImmersion j]
    (hj : j ≫ e ≫ ρ = Spec.map (CommRingCat.ofHom (algebraMap K L))) :
    AffineLCIChartPresentation (identityDualizingChart ρ e he) (B := L)
      (base := 𝟙 (Spec (CommRingCat.of K))) :=
  { extension := Algebra.Extension.self K L
    smooth := by
      haveI : Etale j :=
        ((isOpenImmersion_iff_etale_and_universallyInjective j).mp inferInstance).1
      have he' : ∀ x : Spec (CommRingCat.of L), (j ≫ e) x ∈ ρ.smoothLocus :=
        fun x => he (j x)
      have hsm : SmoothOfRelativeDimension 1 ((j ≫ e) ≫ ρ) :=
        smoothOfRelativeDimension_one_of_mem_smoothLocus ρ (j ≫ e) he'
      have hspec : (j ≫ e) ≫ ρ = Spec.map (CommRingCat.ofHom (algebraMap K L)) := by
        rw [Category.assoc]
        exact hj
      have hcomp : Smooth (Spec.map (CommRingCat.ofHom (algebraMap K L))) := by
        rw [← hspec]
        exact SmoothOfRelativeDimension.smooth 1 ((j ≫ e) ≫ ρ)
      have hring : (algebraMap K L).Smooth :=
        (HasRingHomProperty.Spec_iff (P := @Smooth) (Q := @RingHom.Smooth)).mp hcomp
      exact RingHom.smooth_algebraMap.mp hring
    ambient := j
    ambientOpen := (inferInstance : IsOpenImmersion j)
    source := j
    sourceOpen := (inferInstance : IsOpenImmersion j)
    overBase := by
      change j ≫ (e ≫ ρ) =
        Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫
          𝟙 (Spec (CommRingCat.of K))
      rw [Category.comp_id]
      exact hj
    cartesian := by
      have hmap : algebraMap (Algebra.Extension.self K L).Ring L = RingHom.id L := by
        apply RingHom.ext
        intro x
        exact (Algebra.Extension.self K L).algebraMap_σ x
      change IsPullback j
        (Spec.map (CommRingCat.ofHom (algebraMap (Algebra.Extension.self K L).Ring L)))
        (𝟙 W) j
      rw [hmap]
      change IsPullback j (Spec.map (𝟙 (CommRingCat.of L))) (𝟙 W) j
      rw [Spec.map_id]
      exact IsPullback.id_vert j }

/-- The defining fields of `identityDualizingChart_affinePresentationChoice`. -/
theorem identityDualizingChart_affinePresentationChoice_spec
    {K : Type u} [Field K] {D : Scheme.{u}} {ρ : D ⟶ Spec (CommRingCat.of K)}
    [TauCeti.AlgebraicGeometry.PrestableFamily ρ] {W : Scheme.{u}} (e : W ⟶ D) [Etale e]
    (he : ∀ x : W, e x ∈ ρ.smoothLocus)
    {L : Type u} [CommRing L] [Algebra K L]
    (j : Spec (CommRingCat.of L) ⟶ W) [IsOpenImmersion j]
    (hj : j ≫ e ≫ ρ = Spec.map (CommRingCat.ofHom (algebraMap K L))) :
    (identityDualizingChart_affinePresentationChoice e he j hj).source = j ∧
      (identityDualizingChart_affinePresentationChoice e he j hj).extension =
        Algebra.Extension.self K L ∧
      Algebra.Smooth K L := by
  refine ⟨rfl, rfl, ?_⟩
  haveI : Etale j :=
    ((isOpenImmersion_iff_etale_and_universallyInjective j).mp inferInstance).1
  have he' : ∀ x : Spec (CommRingCat.of L), (j ≫ e) x ∈ ρ.smoothLocus :=
    fun x => he (j x)
  have hsm : SmoothOfRelativeDimension 1 ((j ≫ e) ≫ ρ) :=
    smoothOfRelativeDimension_one_of_mem_smoothLocus ρ (j ≫ e) he'
  have hspec : (j ≫ e) ≫ ρ = Spec.map (CommRingCat.ofHom (algebraMap K L)) := by
    rw [Category.assoc]
    exact hj
  have hcomp : Smooth (Spec.map (CommRingCat.ofHom (algebraMap K L))) := by
    rw [← hspec]
    exact SmoothOfRelativeDimension.smooth 1 ((j ≫ e) ≫ ρ)
  have hring : (algebraMap K L).Smooth :=
    (HasRingHomProperty.Spec_iff (P := @Smooth) (Q := @RingHom.Smooth)).mp hcomp
  exact RingHom.smooth_algebraMap.mp hring

/-- An affine open of a smooth chart of a prestable family gives an affine lci presentation
of the identity chart of its source. -/
theorem identityDualizingChart_affinePresentation
    {K : Type u} [Field K] {D : Scheme.{u}} {ρ : D ⟶ Spec (CommRingCat.of K)}
    [TauCeti.AlgebraicGeometry.PrestableFamily ρ] {W : Scheme.{u}} (e : W ⟶ D) [Etale e]
    (he : ∀ x : W, e x ∈ ρ.smoothLocus)
    {L : Type u} [CommRing L] [Algebra K L]
    (j : Spec (CommRingCat.of L) ⟶ W) [IsOpenImmersion j]
    (hj : j ≫ e ≫ ρ = Spec.map (CommRingCat.ofHom (algebraMap K L))) :
    Nonempty (AffineLCIChartPresentation (identityDualizingChart ρ e he) (B := L)
      (base := 𝟙 (Spec (CommRingCat.of K)))) :=
  ⟨identityDualizingChart_affinePresentationChoice e he j hj⟩

end HodgeAtoms
