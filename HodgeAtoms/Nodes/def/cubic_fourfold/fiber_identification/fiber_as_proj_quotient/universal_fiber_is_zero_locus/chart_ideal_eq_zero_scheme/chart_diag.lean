module

import TauCeti.Algebra.AlgebraicGroup.FiniteType.Product
import TauCeti.RingTheory.GradedAlgebra.Basic
import Oka.RingTheory.MvPolynomial.HomogeneousLocalization
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_cover
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.universal_hypersurface_public.universalCubicChartEquation

public section

open AlgebraicGeometry CategoryTheory HomogeneousLocalization Limits
open scoped BigOperators TensorProduct
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem chart_diag_source_noetherian :
    let V := ↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    let Vdual := V →ₗ[ℂ] ℂ
    let S := SymmetricAlgebra ℂ Vdual
    let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ Vdual
    letI : GradedRing 𝒜 := TauCeti.SymmetricAlgebra.gradedAlgebra ℂ Vdual
    let ℬ : ℕ → Submodule ℂ (MvPolynomial (Fin 6) ℂ) :=
      MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
    letI : GradedRing ℬ := MvPolynomial.gradedAlgebra
    let ιS : Vdual →ₗ[ℂ] S := SymmetricAlgebra.ι ℂ Vdual
    let dualForm (d : Fin 6 →₀ ℕ) : Vdual :=
      (TauCeti.homogeneousCoeffCLM (R := ℂ) (σ := Fin 6) 3 d).toLinearMap
    let E := {d : Fin 6 →₀ ℕ // d.degree = 3}
    letI : Fintype E := (Finsupp.finite_of_degree_eq (σ := Fin 6) 3).fintype
    ∀ (k : E) (i : Fin 6),
      letI : Algebra ℂ (Away 𝒜 (ιS (dualForm k.1))) :=
        HomogeneousLocalization.algebra 𝒜 (.powers (ιS (dualForm k.1)))
      letI : Algebra ℂ (Away ℬ (MvPolynomial.X i)) :=
        HomogeneousLocalization.algebra ℬ (.powers (MvPolynomial.X i))
      IsNoetherianRing (Away 𝒜 (ιS (dualForm k.1)) ⊗[ℂ]
        Away ℬ (MvPolynomial.X i)) := by
  intro V Vdual S 𝒜 ℬ ιS dualForm E k i
  letI : GradedRing 𝒜 := TauCeti.SymmetricAlgebra.gradedAlgebra ℂ Vdual
  letI : GradedRing ℬ := MvPolynomial.gradedAlgebra
  letI : Fintype E := (Finsupp.finite_of_degree_eq (σ := Fin 6) 3).fintype
  letI : Algebra ℂ (Away 𝒜 (ιS (dualForm ↑k))) :=
    HomogeneousLocalization.algebra 𝒜 (.powers (ιS (dualForm k.1)))
  letI : Algebra ℂ (Away ℬ (MvPolynomial.X i)) :=
    HomogeneousLocalization.algebra ℬ (.powers (MvPolynomial.X i))
  -- finite dimensionality of V, hence of its dual
  haveI hVfg : Module.Finite ℂ V := by
    have hv : ∀ v : V, v = ∑ e : E, v.1.coeff e.1 •
        (⟨MvPolynomial.monomial e.1 1,
          (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
            (MvPolynomial.isHomogeneous_monomial 1 e.2)⟩ : V) := by
      intro v
      have hc (e : E) :
          ((v.1.coeff e.1 •
            (⟨MvPolynomial.monomial e.1 1,
              (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
                (MvPolynomial.isHomogeneous_monomial 1 e.2)⟩ : V) :
            MvPolynomial (Fin 6) ℂ)) =
          MvPolynomial.monomial e.1 (v.1.coeff e.1) := by
        change _ • MvPolynomial.monomial e.1 1 = _
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      apply Subtype.ext
      rw [Submodule.coe_sum]
      simp only [Submodule.coe_smul, hc]
      rw [← Finset.sum_subtype (Finsupp.finite_of_degree_eq (σ := Fin 6) 3).toFinset
        (p := fun d => d.degree = 3) (fun d => by simp)
        (fun d => MvPolynomial.monomial d (v.1.coeff d))]
      conv_lhs => rw [v.1.as_sum]
      refine Finset.sum_subset (fun d hd => ?_) (fun d _ hd => ?_)
      · have := v.2 (MvPolynomial.mem_support_iff.mp hd)
        simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finsupp.degree_eq_weight_one]
        exact this
      · rw [MvPolynomial.notMem_support_iff.mp hd, map_zero]
    refine ⟨Finset.univ.image (fun e : E =>
      (⟨MvPolynomial.monomial e.1 1,
        (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
          (MvPolynomial.isHomogeneous_monomial 1 e.2)⟩ : V)), ?_⟩
    rw [eq_top_iff]
    intro v _
    rw [hv v]
    exact Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Finset.mem_image.mpr ⟨e, Finset.mem_univ e, rfl⟩))
  -- the symmetric algebra is finite type over its degree-zero part
  haveI hftS : Algebra.FiniteType (𝒜 0) (SymmetricAlgebra ℂ Vdual) := by
    classical
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℂ) (M := Vdual)
    refine ⟨⟨s.image (SymmetricAlgebra.ι ℂ Vdual), ?_⟩⟩
    rw [Finset.coe_image]
    rw [eq_top_iff]
    have hι : ∀ x : Vdual, SymmetricAlgebra.ι ℂ Vdual x ∈
        Algebra.adjoin (𝒜 0) (SymmetricAlgebra.ι ℂ Vdual '' (s : Set Vdual)) := by
      intro x
      have hx : x ∈ Submodule.span ℂ (s : Set Vdual) := hs ▸ Submodule.mem_top
      induction hx using Submodule.span_induction with
      | mem x hx => exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
      | zero => rw [map_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | smul c x _ hx =>
        rw [LinearMap.map_smul, Algebra.smul_def]
        exact mul_mem (Subalgebra.algebraMap_mem _ (algebraMap ℂ (𝒜 0) c)) hx
    intro a ha
    clear ha
    induction a using SymmetricAlgebra.induction (R := ℂ) (M := Vdual) with
    | algebraMap r => exact Subalgebra.algebraMap_mem _ (algebraMap ℂ (𝒜 0) r)
    | ι x => exact hι x
    | mul a b ha hb => exact mul_mem ha hb
    | add a b ha hb => exact add_mem ha hb
  haveI hnoethS : IsNoetherianRing S :=
    Algebra.FiniteType.isNoetherianRing ℂ (SymmetricAlgebra ℂ Vdual)
  -- dehomogenized chart rings are noetherian (they embed in localizations)
  haveI : IsNoetherianRing (MvPolynomial (Fin 6) ℂ) :=
    Algebra.FiniteType.isNoetherianRing ℂ _
  -- The chart ring is finite type over ℂ by composition of the coefficient map
  -- with the standard finite type map to homogeneous localization.
  haveI hftyA : Algebra.FiniteType ℂ (Away 𝒜 (ιS (dualForm ↑k))) := by
    rw [← RingHom.finiteType_algebraMap, HomogeneousLocalization.algebraMap_eq_comp]
    apply RingHom.FiniteType.comp
    · exact HomogeneousLocalization.Away.finiteType
        (ιS (dualForm ↑k)) 1
        (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule
          (R := ℂ) (M := Vdual) (dualForm ↑k))
    · exact RingHom.FiniteType.of_surjective _
        (SymmetricAlgebra.algebraMap_bijective_gradingZero
          (R := ℂ) (M := Vdual)).surjective
  haveI hnoethA : IsNoetherianRing (Away 𝒜 (ιS (dualForm ↑k))) :=
    Algebra.FiniteType.isNoetherianRing ℂ _
  have hB0surj : Function.Surjective (algebraMap ℂ (ℬ 0)) := by
    intro x
    have hx := x.2
    change (x : MvPolynomial (Fin 6) ℂ) ∈
      MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 0 at hx
    rw [MvPolynomial.homogeneousSubmodule_zero] at hx
    obtain ⟨c, hc⟩ := Submodule.mem_one.mp hx
    refine ⟨c, ?_⟩
    apply Subtype.ext
    simpa [Algebra.smul_def] using hc
  haveI : IsScalarTower ℂ (ℬ 0) (MvPolynomial (Fin 6) ℂ) :=
    TauCeti.GradedAlgebra.isScalarTower_gradeZero ℬ
  haveI hftyB0 : Algebra.FiniteType (ℬ 0) (MvPolynomial (Fin 6) ℂ) :=
    Algebra.FiniteType.of_restrictScalars_finiteType
      (R := ℂ) (S := ℬ 0) (A := MvPolynomial (Fin 6) ℂ)
  haveI hftyB : Algebra.FiniteType ℂ (Away ℬ (MvPolynomial.X i)) := by
    rw [← RingHom.finiteType_algebraMap, HomogeneousLocalization.algebraMap_eq_comp]
    apply RingHom.FiniteType.comp
    · exact HomogeneousLocalization.Away.finiteType
        (MvPolynomial.X i) 1
        (MvPolynomial.X_mem_homogeneousSubmodule_one i)
    · exact RingHom.FiniteType.of_surjective _ hB0surj
  haveI hnoethB : IsNoetherianRing (Away ℬ (MvPolynomial.X i)) :=
    Algebra.FiniteType.isNoetherianRing ℂ _
  -- Their tensor product is finite type over ℂ, hence noetherian.
  haveI hnoethT : IsNoetherianRing (Away 𝒜 (ιS (dualForm ↑k)) ⊗[ℂ]
      Away ℬ (MvPolynomial.X i)) := by
    letI : Algebra.FiniteType ℂ
        (Away 𝒜 (ιS (dualForm ↑k)) ⊗[ℂ] Away ℬ (MvPolynomial.X i)) :=
      TauCeti.FiniteTypeCommHopfAlgCat.tensorProduct_finiteType
        (R := ℂ) (Away 𝒜 (ιS (dualForm ↑k))) (Away ℬ (MvPolynomial.X i))
    exact Algebra.FiniteType.isNoetherianRing ℂ _
  exact hnoethT

private theorem appIso_hom_eq_presheaf {X Y : Scheme}
    (f : X ⟶ Y) [IsOpenImmersion f]
    (hU : IsAffineOpen (f ''ᵁ (⊤ : X.Opens)))
    (hpre : f ⁻¹ᵁ (f ''ᵁ (⊤ : X.Opens)) = ⊤)
    (y : Γ(Y, (⟨f ''ᵁ (⊤ : X.Opens), hU⟩ : Y.affineOpens))) :
    (CategoryTheory.Iso.commRingCatIsoToRingEquiv (f.appIso ⊤)) y =
      CommRingCat.Hom.hom (X.presheaf.map (eqToHom hpre.symm).op)
        (CommRingCat.Hom.hom (f.app (⟨f ''ᵁ (⊤ : X.Opens), hU⟩ : Y.affineOpens)) y) := by
  change (CommRingCat.Hom.hom (f.appIso ⊤).hom) y =
    (CommRingCat.Hom.hom (X.presheaf.map (eqToHom hpre.symm).op))
      ((CommRingCat.Hom.hom (f.app (⟨f ''ᵁ (⊤ : X.Opens), hU⟩ : Y.affineOpens))) y)
  exact congrArg (fun q => CommRingCat.Hom.hom q y) (Scheme.Hom.appIso_hom f ⊤)

/-- The image of the principal chart ideal along each product-chart open
immersion has, on the range open itself, the principal ideal generated by the
dehomogenized chart equation transported to that range open. -/
@[blueprint "section_zero_ideal_equality.chart_diag"]
theorem section_zero_ideal_equality_chart_diag :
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
    ∀ (k : E) (i : Fin 6),
      letI : Algebra ℂ (Away 𝒜 (ιS (dualForm k.1))) :=
        HomogeneousLocalization.algebra 𝒜 (.powers (ιS (dualForm k.1)))
      letI : Algebra ℂ (Away ℬ (MvPolynomial.X i)) :=
        HomogeneousLocalization.algebra ℬ (.powers (MvPolynomial.X i))
      let X := Spec (.of (Away 𝒜 (ιS (dualForm k.1)) ⊗[ℂ]
        Away ℬ (MvPolynomial.X i)))
      let f : X ⟶ P := universalCubicChartImmersion k i
      letI : IsOpenImmersion (f) :=
        universalCubicChartImmersion_isOpenImmersion_and_cover.1 k i
      let U : P.affineOpens := ⟨(f) ''ᵁ ⊤,
        (isAffineOpen_top _).image_of_isOpenImmersion (f)⟩
      ((Scheme.IdealSheafData.ofIdealTop
        (Ideal.span
          {(Scheme.ΓSpecIso (.of
            (Away 𝒜 (ιS (dualForm k.1)) ⊗[ℂ] Away ℬ (MvPolynomial.X i)))).inv.hom
              (universalCubicChartEquation k i)})).map
        (f)).ideal U =
        Ideal.span
          {((f).appIso ⊤).inv
            ((Scheme.ΓSpecIso (.of
              (Away 𝒜 (ιS (dualForm k.1)) ⊗[ℂ] Away ℬ (MvPolynomial.X i)))).inv.hom
                (universalCubicChartEquation k i))} := by
  intro V Vdual S 𝒜 ℬ PV P5 P ιS dualForm E k i X f U
  letI : GradedRing 𝒜 := TauCeti.SymmetricAlgebra.gradedAlgebra ℂ Vdual
  letI : GradedRing ℬ := MvPolynomial.gradedAlgebra
  letI : Algebra ℂ (Away 𝒜 (ιS (dualForm ↑k))) :=
    HomogeneousLocalization.algebra 𝒜 (.powers (ιS (dualForm k.1)))
  letI : Algebra ℂ (Away ℬ (MvPolynomial.X i)) :=
    HomogeneousLocalization.algebra ℬ (.powers (MvPolynomial.X i))
  haveI : IsOpenImmersion f :=
    universalCubicChartImmersion_isOpenImmersion_and_cover.1 k i
  haveI : Fintype E := (Finsupp.finite_of_degree_eq (σ := Fin 6) 3).fintype
  haveI : IsNoetherianRing (Away 𝒜 (ιS (dualForm ↑k)) ⊗[ℂ]
      Away ℬ (MvPolynomial.X i)) := chart_diag_source_noetherian k i
  haveI : QuasiCompact f := inferInstance
  let g := (Scheme.ΓSpecIso (.of
    (Away 𝒜 (ιS (dualForm k.1)) ⊗[ℂ] Away ℬ (MvPolynomial.X i)))).inv.hom
      (universalCubicChartEquation k i)
  have hpre : f ⁻¹ᵁ (U : P.Opens) = ⊤ :=
    Scheme.Hom.preimage_image_eq f ⊤
  have hAff : IsAffineOpen (f ⁻¹ᵁ (U : P.Opens)) := by
    rw [hpre]
    exact isAffineOpen_top _
  rw [Scheme.IdealSheafData.ideal_map _ _ U hAff,
    Scheme.IdealSheafData.ofIdealTop_ideal]
  ext x
  simp only [Ideal.mem_comap, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
  let ρ := CommRingCat.Hom.hom (X.presheaf.map (eqToHom hpre).op)
  let σ := CommRingCat.Hom.hom (X.presheaf.map (eqToHom hpre.symm).op)
  let η := CommRingCat.Hom.hom (f.app U)
  let e := CategoryTheory.Iso.commRingCatIsoToRingEquiv (f.appIso ⊤)
  let ψ := e.symm
  have hmapρ : CommRingCat.Hom.hom
      (X.presheaf.map (homOfLE (show f ⁻¹ᵁ (U : P.Opens) ≤ ⊤ from le_top)).op) = ρ := by
    congr 1
  have hσρ (y : ↑Γ(X, ⊤)) : σ (ρ y) = y := by simp [σ, ρ]
  have hρσ (y : ↑Γ(X, f ⁻¹ᵁ (U : P.Opens))) : ρ (σ y) = y := by simp [σ, ρ]
  have heval (y : ↑Γ(P, U)) : e y = σ (η y) :=
    appIso_hom_eq_presheaf f U.2 hpre y
  constructor
  · intro h
    have h' : ρ g ∣ η x := by
      rw [← hmapρ]
      exact h
    have h'' := map_dvd σ h'
    rw [hσρ, ← heval x] at h''
    have h''' := map_dvd ψ h''
    have hfinal : e.symm g ∣ x := by
      simpa only [ψ, e.symm_apply_apply] using h'''
    change e.symm g ∣ x
    exact hfinal
  · intro h
    change e.symm g ∣ x at h
    have h' : g ∣ e x := by
      simpa only [e.apply_symm_apply] using map_dvd e h
    have h'' := map_dvd ρ h'
    rw [heval x, hρσ] at h''
    rw [hmapρ]
    exact h''
