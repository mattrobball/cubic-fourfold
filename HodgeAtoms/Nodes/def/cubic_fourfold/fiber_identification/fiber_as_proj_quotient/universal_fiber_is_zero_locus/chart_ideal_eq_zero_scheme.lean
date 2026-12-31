module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.universal_hypersurface.ideal
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.universal_hypersurface.ideal.api
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.evaluation_section
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.hInv
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_eq
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_restriction_section.zero_scheme_pullback.section_zero_scheme_ideal_public.section_zero_scheme_ideal
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.universal_hypersurface_public.universalCubicChartEquation
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.universal_hypersurface_public.universalCubicChartImmersion

public section

open AlgebraicGeometry CategoryTheory HomogeneousLocalization Limits
open scoped BigOperators TensorProduct
attribute [local instance] MvPolynomial.gradedAlgebra


/-!
The ambient product, its product-chart immersions and chart equations, the
evaluation section, and the universal hypersurface ideal are the existing
providers.  The remaining proposition is the comparison of their canonical
ideal sheaves.
-/

@[blueprint "def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.section_zero_ideal_equality"]
theorem section_zero_ideal_equality :
    let V := ↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    let Vdual := V →ₗ[ℂ] ℂ
    let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ Vdual
    letI : GradedRing 𝒜 := TauCeti.SymmetricAlgebra.gradedAlgebra ℂ Vdual
    let ℬ : ℕ → Submodule ℂ (MvPolynomial (Fin 6) ℂ) :=
      MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
    letI : GradedRing ℬ := MvPolynomial.gradedAlgebra
    let PV := «def.parameter_space_of_cubics.projective_space_of_forms»
    let P5 := relativeProjOverComplex (MvPolynomial (Fin 6) ℂ) ℬ
    let P := pullback PV.hom P5.hom
    let I : Scheme.IdealSheafData P := universalCubicHypersurfaceIdeal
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
      ⟩;
      I =
        Classical.choose
          («ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_restriction_section.zero_scheme_pullback.section_zero_scheme_ideal»
            P lineBundle σ) ∧
        I.subscheme =
          «ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.section_divisor_split.regular_section_divisor.zero_scheme_cartier.zero_scheme_definition»
            P L hInv σ := by
  let PV := «def.parameter_space_of_cubics.projective_space_of_forms»
  let P5 := relativeProjOverComplex (MvPolynomial (Fin 6) ℂ)
    (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
  let P := pullback PV.hom P5.hom
  obtain ⟨hChartInv⟩ := section_zero_ideal_equality_hInv
  refine ⟨?_, ?_⟩
  · intro x
    obtain ⟨_, _, U, _, hx, hTriv⟩ := hChartInv x
    exact ⟨U, hx, hTriv⟩
  · intro lineBundle
    have hJ0 := Classical.choose_spec
      («ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_restriction_section.zero_scheme_pullback.section_zero_scheme_ideal» P lineBundle
        «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.evaluation_section».2)
    obtain ⟨hJ0frame, hJ0aff, hJ0sub, hJ0uniq⟩ := hJ0
    have hIeq := universalCubicHypersurfaceIdeal_def.trans
      (section_zero_ideal_equality_chart_eq _ hJ0frame)
    refine ⟨hIeq, ?_⟩
    exact (congrArg Scheme.IdealSheafData.subscheme hIeq).trans (hJ0sub _)

@[blueprint "def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme"]
theorem «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme» :
    let V := ↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    let Vdual := V →ₗ[ℂ] ℂ
    let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ Vdual
    letI : GradedRing 𝒜 := TauCeti.SymmetricAlgebra.gradedAlgebra ℂ Vdual
    let ℬ : ℕ → Submodule ℂ (MvPolynomial (Fin 6) ℂ) :=
      MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
    letI : GradedRing ℬ := MvPolynomial.gradedAlgebra
    let PV := «def.parameter_space_of_cubics.projective_space_of_forms»
    let P5 := relativeProjOverComplex (MvPolynomial (Fin 6) ℂ) ℬ
    let P := pullback PV.hom P5.hom
    let E := {d : Fin 6 →₀ ℕ // d.degree = 3}
    letI : Fintype E := (Finsupp.finite_of_degree_eq (σ := Fin 6) 3).fintype
    let I : Scheme.IdealSheafData P := universalCubicHypersurfaceIdeal
    let L := «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.evaluation_section».1
    let σ := «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.evaluation_section».2
    ((∀ (k : E) (i : Fin 6), IsOpenImmersion (universalCubicChartImmersion k i)) ∧
      ∀ x : ↥P, ∃ (k : E) (i : Fin 6),
        x ∈ Set.range (universalCubicChartImmersion k i)) ∧
    (∀ (k : E) (i : Fin 6),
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
      let p1 : P ⟶ Proj 𝒜 := pullback.fst PV.hom P5.hom
      let p2 : P ⟶ Proj ℬ := pullback.snd PV.hom P5.hom
      let ιS : Vdual →ₗ[ℂ] S := SymmetricAlgebra.ι ℂ Vdual
      let dualForm (d : Fin 6 →₀ ℕ) : Vdual :=
        (TauCeti.homogeneousCoeffCLM (R := ℂ) (σ := Fin 6) 3 d).toLinearMap
      letI : Algebra ℂ (Away 𝒜 (ιS (dualForm k.1))) :=
        HomogeneousLocalization.algebra 𝒜 (.powers (ιS (dualForm k.1)))
      letI : Algebra ℂ (Away ℬ (MvPolynomial.X i)) :=
        HomogeneousLocalization.algebra ℬ (.powers (MvPolynomial.X i))
      let j := universalCubicChartImmersion k i
      let Y := Spec (.of (Away 𝒜 (ιS (dualForm k.1)) ⊗[ℂ] Away ℬ (MvPolynomial.X i)))
      let F : P.Modules :=
        (Scheme.Modules.pullback p1).obj (Proj.twistingSheaf 𝒜 1)
      let G : P.Modules :=
        (Scheme.Modules.pullback p2).obj (Proj.twistingSheaf ℬ 3)
      let T : Σ Q : P.Modules, ∀ U : P.Opens,
          Γ(F, U) → Γ(G, U) → Γ(Q, U) :=
        «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.module_tensor»
          P F G
      let L :=
        «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.evaluation_section».1
      let σ :=
        «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.evaluation_section».2
      let sₖ : Γ(F, ⊤) :=
        ((Scheme.Modules.pullbackPushforwardAdjunction p1).unit.app
          (Proj.twistingSheaf 𝒜 1)).app ⊤
            (AlgebraicGeometry.Proj.toTwistingSheaf 𝒜 (j := 1) rfl ⊤
              ⟨ιS (dualForm k.1), by
                exact TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ Vdual (dualForm k.1)⟩)
      let xi_mem : MvPolynomial.X (R := ℂ) i ∈ ℬ 1 :=
        MvPolynomial.isHomogeneous_X _ _
      let xi3_mem : (MvPolynomial.X (R := ℂ) i) ^ 3 ∈ ℬ 3 := by
        simpa only [smul_eq_mul] using SetLike.pow_mem_graded 3 xi_mem
      let tᵢ : Γ(G, ⊤) :=
        ((Scheme.Modules.pullbackPushforwardAdjunction p2).unit.app
          (Proj.twistingSheaf ℬ 3)).app ⊤
            (AlgebraicGeometry.Proj.toTwistingSheaf ℬ (j := 3) rfl ⊤
              ⟨(MvPolynomial.X (R := ℂ) i) ^ 3, xi3_mem⟩)
      let τ : Γ(L, ⊤) := T.2 ⊤ sₖ tᵢ
      let η : Γ((Scheme.Modules.pullback j).obj L, ⊤) :=
        ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app L).app ⊤ τ
      let ησ : Γ((Scheme.Modules.pullback j).obj L, ⊤) :=
        ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app L).app ⊤ σ
      let f := universalCubicChartEquation k i
      (∃ φ : (show Y.Modules from SheafOfModules.unit Y.ringCatSheaf) ⟶
          (Scheme.Modules.pullback j).obj L,
        φ.app ⊤ (1 : Γ(Y, ⊤)) = η ∧ IsIso φ) ∧
        ησ =
          (Scheme.ΓSpecIso
            (CommRingCat.of (Away 𝒜 (ιS (dualForm k.1)) ⊗[ℂ]
              Away ℬ (MvPolynomial.X i)))).inv f • η) ∧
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
      ⟩;
      I =
        Classical.choose
          («ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_restriction_section.zero_scheme_pullback.section_zero_scheme_ideal»
            P lineBundle σ) ∧
        I.subscheme =
          «ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.section_divisor_split.regular_section_divisor.zero_scheme_cartier.zero_scheme_definition»
            P L hInv σ := by
  constructor
  · exact universalCubicChartImmersion_isOpenImmersion_and_cover
  · constructor
    · intro k i
      exact «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization» k i
    · exact section_zero_ideal_equality
