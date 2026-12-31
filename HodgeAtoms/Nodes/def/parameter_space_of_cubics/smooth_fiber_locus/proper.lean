module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Proper
import TauCeti.RingTheory.MvPolynomial.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_restriction_section.zero_scheme_pullback.section_zero_scheme_ideal_public.section_zero_scheme_ideal
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.universal_hypersurface_public.universal_hypersurface

public section

open AlgebraicGeometry CategoryTheory

/-- The zero scheme of the tautological evaluation section on the product of
the projective space of cubic forms and projective five-space is the universal
cubic hypersurface. Its projection to the projective space of cubic forms is
proper and locally of finite presentation. -/
@[blueprint "def.parameter_space_of_cubics.smooth_fiber_locus.proper"]
theorem «def.parameter_space_of_cubics.smooth_fiber_locus.proper» :
    let PV := «def.parameter_space_of_cubics.projective_space_of_forms»
    let V := ↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    let Vdual := V →ₗ[ℂ] ℂ
    let S := SymmetricAlgebra ℂ Vdual
    let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ Vdual
    letI : GradedRing 𝒜 := TauCeti.SymmetricAlgebra.gradedAlgebra ℂ Vdual
    let ℬ : ℕ → Submodule ℂ (MvPolynomial (Fin 6) ℂ) :=
      MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
    letI : GradedRing ℬ := MvPolynomial.gradedAlgebra
    let P5 := relativeProjOverComplex (MvPolynomial (Fin 6) ℂ) ℬ
    let P := Limits.pullback PV.hom P5.hom
    let p₁ := Limits.pullback.fst PV.hom P5.hom
    let L := «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.evaluation_section».1
    let σ := «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.evaluation_section».2
    ∃ hInv : ∀ x : P, ∃ U : P.affineOpens, x ∈ U.1 ∧
      Nonempty ((Scheme.Modules.restrictFunctor U.1.ι).obj L ≅
        SheafOfModules.unit U.1.toScheme.ringCatSheaf),
      let lineBundle : TauCeti.AlgebraicGeometry.InvertibleSheaf P := ⟨L, by
        apply (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_iff_exists_isOpenCover).2
        let W : P → P.Opens := fun x => (Classical.choose (hInv x)).1
        have hCover : TopologicalSpace.IsOpenCover W :=
          TopologicalSpace.IsOpenCover.mk (top_unique fun x _ =>
            TopologicalSpace.Opens.mem_iSup.mpr ⟨x, (Classical.choose_spec (hInv x)).1⟩)
        refine ⟨P, W, hCover, ?_⟩
        intro x
        exact ⟨(Classical.choice (Classical.choose_spec (hInv x)).2).symm⟩
      ⟩
      let I := Classical.choose
        («ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_restriction_section.zero_scheme_pullback.section_zero_scheme_ideal»
          P lineBundle σ)
      IsProper (I.subschemeι ≫ p₁) ∧
        LocallyOfFinitePresentation (I.subschemeι ≫ p₁) ∧
        IsProper «def.parameter_space_of_cubics.universal_hypersurface».hom ∧
        LocallyOfFinitePresentation «def.parameter_space_of_cubics.universal_hypersurface».hom := by
  refine ⟨Classical.choose section_zero_ideal_equality, ?_⟩
  intro lineBundle I
  let _ : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) :=
    MvPolynomial.gradedAlgebra
  have hV : Module.Finite ℂ ↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3) :=
    TauCeti.homogeneousSubmodule_moduleFinite 3
  have hPV : IsProper «def.parameter_space_of_cubics.projective_space_of_forms».hom := by
    change IsProper (TauCeti.SymmetricAlgebra.projToSpec ℂ
      (↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3) →ₗ[ℂ] ℂ))
    infer_instance
  have hFin0 : Module.Finite ℂ ↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 0) :=
    TauCeti.homogeneousSubmodule_moduleFinite 0
  have hInt : Algebra.IsIntegral ℂ ↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 0) :=
    Algebra.IsIntegral.of_finite ℂ _
  have hP5 : IsProper (relativeProjOverComplex (MvPolynomial (Fin 6) ℂ)
      (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)).hom := by
    change IsProper (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ))
    infer_instance
  have key : ∀ J : Scheme.IdealSheafData (Limits.pullback
      «def.parameter_space_of_cubics.projective_space_of_forms».hom
      (relativeProjOverComplex (MvPolynomial (Fin 6) ℂ)
        (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)).hom),
      IsProper (J.subschemeι ≫ Limits.pullback.fst _ _) ∧
        LocallyOfFinitePresentation (J.subschemeι ≫ Limits.pullback.fst
          «def.parameter_space_of_cubics.projective_space_of_forms».hom
          (relativeProjOverComplex (MvPolynomial (Fin 6) ℂ)
            (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)).hom) := by
    intro J
    have hLoc : IsLocallyNoetherian
        «def.parameter_space_of_cubics.projective_space_of_forms».left :=
      LocallyOfFiniteType.isLocallyNoetherian
        «def.parameter_space_of_cubics.projective_space_of_forms».hom
    exact ⟨inferInstance, inferInstance⟩
  exact ⟨(key I).1, (key I).2, (key _).1, (key _).2⟩
