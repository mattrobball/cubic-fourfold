module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.split_node_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.split_node_chart.lci_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.affine_lci_chart_presentation
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.RingHom.Smooth

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

universe u

noncomputable instance SplitNodeChart.instAlgebraAmbientRingK
    {K : Type u} [Field K] {D : Scheme.{u}} {ρ : D ⟶ Spec (CommRingCat.of K)}
    (A : SplitNodeChart ρ) : Algebra K A.ambientRing :=
  RingHom.toAlgebra
    (RingHom.comp (algebraMap (MvPolynomial (Fin 2) K) A.ambientRing)
      (algebraMap K (MvPolynomial (Fin 2) K)))

noncomputable instance SplitNodeChart.instAlgebraChartRingK
    {K : Type u} [Field K] {D : Scheme.{u}} {ρ : D ⟶ Spec (CommRingCat.of K)}
    (A : SplitNodeChart ρ) : Algebra K A.chartRing :=
  RingHom.toAlgebra
    (RingHom.comp A.restrict
      (RingHom.comp (algebraMap (MvPolynomial (Fin 2) K) A.ambientRing)
        (algebraMap K (MvPolynomial (Fin 2) K))))

/-- The split node chart itself is an affine lci chart presentation over the base field,
with its ambient and source rings. -/
noncomputable abbrev SplitNodeChart.affinePresentationChoice
    {K : Type u} [Field K] {D : Scheme.{u}} {ρ : D ⟶ Spec (CommRingCat.of K)}
    [TauCeti.AlgebraicGeometry.PrestableFamily ρ] (A : SplitNodeChart ρ) :
    AffineLCIChartPresentation A.lciChart (B := A.chartRing)
      (base := 𝟙 (Spec (CommRingCat.of K))) := by
  classical
  let P : Algebra.Extension.{u} K A.chartRing :=
    Algebra.Extension.ofSurjective
      { A.restrict with commutes' := fun _ => rfl } A.restrict_surjective
  have hp_eq : A.lciChart.p =
      Spec.map (CommRingCat.ofHom (algebraMap K A.ambientRing)) := by
    have e : (algebraMap K A.ambientRing : K →+* A.ambientRing) =
        RingHom.comp (algebraMap (MvPolynomial (Fin 2) K) A.ambientRing)
          (algebraMap K (MvPolynomial (Fin 2) K)) := rfl
    have yk : A.lciChart.p =
        Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin 2) K) A.ambientRing)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin 2) K))) := rfl
    rw [e, yk, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hsmooth : Algebra.Smooth K A.ambientRing := by
    haveI : SmoothOfRelativeDimension 2 A.lciChart.p := A.lciChart.smooth
    have hcomp : Smooth
        (Spec.map (CommRingCat.ofHom (algebraMap K A.ambientRing))) := by
      rw [← hp_eq]
      exact SmoothOfRelativeDimension.smooth 2 A.lciChart.p
    have hring : (algebraMap K A.ambientRing).Smooth :=
      (HasRingHomProperty.Spec_iff (P := @Smooth) (Q := @RingHom.Smooth)).mp hcomp
    exact RingHom.smooth_algebraMap.mp hring
  have hmapP : algebraMap P.Ring A.chartRing = A.restrict := rfl
  have hOI₀ : IsOpenImmersion (𝟙 (Spec (CommRingCat.of A.ambientRing))) := by
    show PresheafedSpace.IsOpenImmersion _
    infer_instance
  have hOI₁ : IsOpenImmersion (𝟙 (Spec (CommRingCat.of A.chartRing))) := by
    show PresheafedSpace.IsOpenImmersion _
    infer_instance
  refine {
    extension := P
    smooth := hsmooth
    ambient := 𝟙 (Spec (CommRingCat.of A.ambientRing))
    ambientOpen := hOI₀
    source := 𝟙 (Spec (CommRingCat.of A.chartRing))
    sourceOpen := hOI₁
    overBase := by
      change A.lciChart.p =
        Spec.map (CommRingCat.ofHom (algebraMap K A.ambientRing)) ≫
          𝟙 (Spec (CommRingCat.of K))
      rw [Category.comp_id]
      exact hp_eq
    cartesian := by
      change IsPullback (𝟙 (Spec (CommRingCat.of A.chartRing)))
        (Spec.map (CommRingCat.ofHom (algebraMap P.Ring A.chartRing)))
        A.lciChart.i
        (𝟙 (Spec (CommRingCat.of A.ambientRing)))
      rw [hmapP]
      exact IsPullback.of_id_fst
  }

/-- The defining fields of `SplitNodeChart.affinePresentationChoice`. -/
theorem SplitNodeChart.affinePresentationChoice_spec
    {K : Type u} [Field K] {D : Scheme.{u}} {ρ : D ⟶ Spec (CommRingCat.of K)}
    [TauCeti.AlgebraicGeometry.PrestableFamily ρ] (A : SplitNodeChart ρ) :
    (A.affinePresentationChoice).source = 𝟙 (Spec (CommRingCat.of A.chartRing)) ∧
    (A.affinePresentationChoice).extension =
      Algebra.Extension.ofSurjective
        { A.restrict with commutes' := fun _ => rfl } A.restrict_surjective := by
  exact ⟨rfl, rfl⟩

/-- The split node chart itself is an affine lci chart presentation over the base field,
with its ambient and source rings. -/
theorem SplitNodeChart.affinePresentation
    {K : Type u} [Field K] {D : Scheme.{u}} {ρ : D ⟶ Spec (CommRingCat.of K)}
    [TauCeti.AlgebraicGeometry.PrestableFamily ρ] (A : SplitNodeChart ρ) :
    Nonempty (AffineLCIChartPresentation A.lciChart (B := A.chartRing)
      (base := 𝟙 (Spec (CommRingCat.of K)))) :=
  ⟨A.affinePresentationChoice⟩

end HodgeAtoms
