module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.evaluation_section
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_le
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.le_chart
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.universal_hypersurface_public.universalCubicChartEquation
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.universal_hypersurface_public.universalCubicChartImmersion

public section

open AlgebraicGeometry CategoryTheory HomogeneousLocalization Limits
open scoped BigOperators TensorProduct
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The intersection I of the pushed-forward principal chart ideals equals every
ideal sheaf satisfying the local-frame description of the zero-scheme ideal. -/
@[blueprint "section_zero_ideal_equality.chart_eq"]
theorem section_zero_ideal_equality_chart_eq :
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
      (⨅ k : E, ⨅ i : Fin 6,
        letI : Algebra ℂ (Away 𝒜 (ιS (dualForm k.1))) :=
          HomogeneousLocalization.algebra 𝒜 (.powers (ιS (dualForm k.1)))
        letI : Algebra ℂ (Away ℬ (MvPolynomial.X i)) :=
          HomogeneousLocalization.algebra ℬ (.powers (MvPolynomial.X i))
        (Scheme.IdealSheafData.ofIdealTop
          (Ideal.span
            {(Scheme.ΓSpecIso (.of
              (Away 𝒜 (ιS (dualForm k.1)) ⊗[ℂ] Away ℬ (MvPolynomial.X i)))).inv.hom
                (universalCubicChartEquation k i)})).map
          (universalCubicChartImmersion k i)) = J := by
  dsimp
  intro J hJ
  exact le_antisymm
    (section_zero_ideal_equality_chart_le J hJ)
    (section_zero_ideal_equality_le_chart J hJ)
