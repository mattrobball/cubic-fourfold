module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.evaluation_section
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_cover
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.frame_pullback
import Hironaka.Resolution.Algebraic.Kol07.Prop37.Prop37Descent
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.universal_hypersurface_public.universalCubicChartEquation
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.universal_hypersurface_public.universalCubicChartImmersion

public section

open AlgebraicGeometry CategoryTheory HomogeneousLocalization Limits
open scoped BigOperators TensorProduct
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Every ideal sheaf satisfying the local-frame description of the zero-scheme
ideal is above the intersection I of the pushed-forward principal chart ideals. -/
@[blueprint "section_zero_ideal_equality.le_chart"]
theorem section_zero_ideal_equality_le_chart :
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
    let ιS : Vdual →ₗ[ℂ] S := SymmetricAlgebra.ι ℂ Vdual
    let dualForm (d : Fin 6 →₀ ℕ) : Vdual :=
      (TauCeti.homogeneousCoeffCLM (R := ℂ) (σ := Fin 6) 3 d).toLinearMap
    let E := {d : Fin 6 →₀ ℕ // d.degree = 3}
    letI : Fintype E := (Finsupp.finite_of_degree_eq (σ := Fin 6) 3).fintype
    let L := «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.evaluation_section».1
    let σ := «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.evaluation_section».2
    ∀ (J : Scheme.IdealSheafData P),
      (∀ (W : P.Opens)
        (frame : (Scheme.Modules.restrictFunctor W.ι).obj L ≅
          SheafOfModules.unit W.toScheme.ringCatSheaf),
        J.comap W.ι = Scheme.IdealSheafData.ofIdealTop
          (Ideal.span (Set.singleton
            (frame.hom.app ⊤
              ((L.restrictAppIso W.ι ⊤).inv
                (L.presheaf.map (homOfLE (show W.ι ''ᵁ ⊤ ≤ ⊤ from le_top)).op σ)))))) →
      J ≤ (⨅ k : E, ⨅ i : Fin 6,
        letI : Algebra ℂ (Away 𝒜 (ιS (dualForm k.1))) :=
          HomogeneousLocalization.algebra 𝒜 (.powers (ιS (dualForm k.1)))
        letI : Algebra ℂ (Away ℬ (MvPolynomial.X i)) :=
          HomogeneousLocalization.algebra ℬ (.powers (MvPolynomial.X i))
        (Scheme.IdealSheafData.ofIdealTop
          (Ideal.span
            {(Scheme.ΓSpecIso (.of
              (Away 𝒜 (ιS (dualForm k.1)) ⊗[ℂ] Away ℬ (MvPolynomial.X i)))).inv.hom
                (universalCubicChartEquation k i)})).map
          (universalCubicChartImmersion k i)) := by
  intros
  rename_i V Vdual S A B PV P5 P iS dualForm E L sigma J hJ
  classical
  letI : GradedRing A := TauCeti.SymmetricAlgebra.gradedAlgebra ℂ Vdual
  letI : GradedRing B := MvPolynomial.gradedAlgebra
  letI : Fintype E := (Finsupp.finite_of_degree_eq (σ := Fin 6) 3).fintype
  let chart := fun a : E × Fin 6 => universalCubicChartImmersion a.1 a.2
  letI : ∀ a, IsOpenImmersion (chart a) := fun a =>
    (universalCubicChartImmersion_isOpenImmersion_and_cover).1 a.1 a.2
  let U : P.OpenCover := Hironaka.Sequence.familyCover chart (by
    intro x
    obtain ⟨k, i, hx⟩ :=
      (universalCubicChartImmersion_isOpenImmersion_and_cover).2 x
    obtain ⟨y, hy⟩ := Set.mem_range.mp hx
    exact ⟨(k, i), y, hy⟩)
  have hcoverJ : (⨅ a : E × Fin 6, (J.comap (chart a)).map (chart a)) = J := by
    simpa [U, Hironaka.Sequence.familyCover, Scheme.Cover.mkOfCovers, chart] using
      (Scheme.IdealSheafData.iInf_map_comap_openCover J U)
  rw [← hcoverJ, iInf_prod]
  apply iInf_mono
  intro k
  apply iInf_mono
  intro i
  rw [show chart (k, i) = universalCubicChartImmersion k i by rfl,
    section_zero_ideal_equality_frame_pullback J hJ k i]
