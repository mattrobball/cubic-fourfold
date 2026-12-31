module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.evaluation_section
public import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_cover
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization

public section

open AlgebraicGeometry CategoryTheory HomogeneousLocalization Limits
open scoped BigOperators TensorProduct
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Every point of the product P(V) x P^5 lies in a product-chart range open on
which the evaluation bundle L is trivial. -/
@[blueprint "section_zero_ideal_equality.hInv"]
theorem section_zero_ideal_equality_hInv :
    let V := ↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    let Vdual := V →ₗ[ℂ] ℂ
    let S := SymmetricAlgebra ℂ Vdual
    let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ Vdual
    letI : GradedRing 𝒜 := TauCeti.SymmetricAlgebra.gradedAlgebra ℂ Vdual
    let ℬ : ℕ → Submodule ℂ (MvPolynomial (Fin 6) ℂ) :=
      MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
    letI : GradedRing ℬ := MvPolynomial.gradedAlgebra
    let PV := «def.parameter_space_of_cubics.projective_space_of_forms»
    let P5 := relativeProjOverComplex (MvPolynomial (Fin 6) ℂ) ℬ
    let P := pullback PV.hom P5.hom
    let L := «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.evaluation_section».1
    Nonempty (∀ x : P, ∃ (k : {d : Fin 6 →₀ ℕ // d.degree = 3}) (i : Fin 6)
        (U : P.affineOpens),
      letI := universalCubicChartImmersion_isOpenImmersion_and_cover.1 k i
      U.1 = (universalCubicChartImmersion k i).opensRange ∧ x ∈ U.1 ∧
      Nonempty ((Scheme.Modules.restrictFunctor U.1.ι).obj L ≅
        SheafOfModules.unit U.1.toScheme.ringCatSheaf)) := by
  let PV := «def.parameter_space_of_cubics.projective_space_of_forms»
  let P5 := relativeProjOverComplex (MvPolynomial (Fin 6) ℂ)
    (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
  let P := pullback PV.hom P5.hom
  refine ⟨?_⟩
  intro x
  obtain ⟨k, i, hx⟩ :=
    (universalCubicChartImmersion_isOpenImmersion_and_cover).2 x
  have : IsOpenImmersion (universalCubicChartImmersion k i) :=
    (universalCubicChartImmersion_isOpenImmersion_and_cover).1 k i
  have hAff : IsAffineOpen (universalCubicChartImmersion k i).opensRange := by
    rw [← (universalCubicChartImmersion k i).image_top_eq_opensRange]
    exact (isAffineOpen_top _).image_of_isOpenImmersion
      (universalCubicChartImmersion k i)
  let U : P.affineOpens := ⟨(universalCubicChartImmersion k i).opensRange, hAff⟩
  refine ⟨k, i, U, rfl, ?_, ?_⟩
  · exact (universalCubicChartImmersion k i).mem_opensRange.mpr hx
  · obtain ⟨⟨φ, hφ1, hφiso⟩, hform⟩ :=
      «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization» k i
    have hRange : Set.range U.1.ι ⊆
        Set.range (universalCubicChartImmersion k i) := by
      rintro y ⟨z, rfl⟩
      have hz : z.1 ∈ (universalCubicChartImmersion k i).opensRange := z.2
      obtain ⟨w, hw⟩ := (universalCubicChartImmersion k i).mem_opensRange.mp hz
      exact ⟨w, hw⟩
    let kk := IsOpenImmersion.lift (universalCubicChartImmersion k i)
      U.1.ι hRange
    have hComp : kk ≫ (universalCubicChartImmersion k i) =
        U.1.ι :=
      IsOpenImmersion.lift_fac _ _ _
    have hTriv :=
      ((Scheme.Modules.restrictFunctorIsoPullback
        (universalCubicChartImmersion k i)).app
        «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.evaluation_section».1) ≪≫
        (asIso φ).symm
    have hTransport :=
      (Scheme.Modules.restrictUnitIso kk).symm ≪≫
        ((Scheme.Modules.restrictFunctor kk).mapIso hTriv.symm) ≪≫
          (((Scheme.Modules.restrictFunctorComp kk
            (universalCubicChartImmersion k i)).app
            «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.evaluation_section».1).symm) ≪≫
              ((Scheme.Modules.restrictFunctorCongr hComp).app
                «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.evaluation_section».1)
    exact ⟨hTransport.symm⟩
