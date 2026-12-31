module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.DifferentialForm.LogDeriv
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.ComplexManifold
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars

public section

open scoped Manifold ContDiff ComplexConjugate Topology
open Filter Set

namespace HodgeAtoms

/-- Type-(1,0) derivatives of metric potentials obey the logarithmic transition law. -/
@[blueprint "chern_local_connection"]
theorem chernLocalConnection {n : ℕ} (Y : Type) [TopologicalSpace Y] [T2Space Y]
    [SecondCountableTopology Y] [ChartedSpace (Fin n → ℂ) Y] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y]
    [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ Y] {ι : Type} (Z : VectorBundleCore ℂ Y ℂ ι)
    (_hZ : Z.IsContMDiff 𝓘(ℂ, Fin n → ℂ) ω)
    (φ : ι → Y → ℝ)
    (_hφ : (∀ j, ContMDiffOn 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℝ) ∞ (φ j) (Z.baseSet j)))
    (_hchange : (∀ j k y, y ∈ Z.baseSet j ∩ Z.baseSet k →
      φ j y - φ k y = Real.log (‖Z.coordChange j k y (1 : ℂ)‖ ^ 2))) :
    let θ : ι → TauCeti.RoughForm 𝓘(ℝ, Fin n → ℂ) Y ℂ 1 := fun j y ↦
      ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) Y).toEndomorphism y).typeProjection 1 0
        (TauCeti.mextDeriv
          (TauCeti.RoughForm.ofFunction 𝓘(ℝ, Fin n → ℂ) (fun x ↦ (φ j x : ℂ))) y)
    (∀ j y, y ∈ Z.baseSet j →
      ContMDiffAt 𝓘(ℝ, Fin n → ℂ)
        (𝓘(ℝ, Fin n → ℂ).prod 𝓘(ℝ, (Fin n → ℂ) [⋀^Fin 1]→L[ℝ] ℂ)) ∞
        (fun x ↦ Bundle.TotalSpace.mk' ((Fin n → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) x (θ j x)) y) ∧
    (∀ j k y, y ∈ Z.baseSet j ∩ Z.baseSet k →
      θ j y - θ k y =
        TauCeti.mlogDeriv 𝓘(ℝ, Fin n → ℂ) (fun x ↦ Z.coordChange j k x (1 : ℂ)) y) ∧
    (∀ j k y, y ∈ Z.baseSet j ∩ Z.baseSet k →
      TauCeti.mextDeriv (θ j) y = TauCeti.mextDeriv (θ k) y) := by
  let J := TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) Y
  let θ : ι → TauCeti.RoughForm 𝓘(ℝ, Fin n → ℂ) Y ℂ 1 := fun j y ↦
    (J.toEndomorphism y).typeProjection 1 0
      (TauCeti.mextDeriv
        (TauCeti.RoughForm.ofFunction 𝓘(ℝ, Fin n → ℂ) (fun x ↦ (φ j x : ℂ))) y)
  have hg_smoothC : ∀ j k y, y ∈ Z.baseSet j ∩ Z.baseSet k →
      ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, ℂ) ω (fun x ↦ Z.coordChange j k x (1 : ℂ)) y := by
    intro j k y hy
    have hZjk : ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, ℂ →L[ℂ] ℂ) ω (Z.coordChange j k) y :=
      (_hZ.contMDiffOn_coordChange j k y hy).contMDiffAt
        (((Z.isOpen_baseSet j).inter (Z.isOpen_baseSet k)).mem_nhds hy)
    exact ((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).contDiff.contMDiff.contMDiffAt).comp y hZjk
  have hg_smoothR : ∀ j k y, y ∈ Z.baseSet j ∩ Z.baseSet k →
      ContMDiffAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℂ) ∞ (fun x ↦ Z.coordChange j k x (1 : ℂ)) y := by
    intro j k y hy
    have h := (hg_smoothC j k y hy).restrictScalars ℝ
    rw [modelWithCornersSelf_restrictScalars, modelWithCornersSelf_restrictScalars] at h
    exact h.of_le (by simp)
  have hg_ne_zero : ∀ j k y, y ∈ Z.baseSet j ∩ Z.baseSet k →
      Z.coordChange j k y (1 : ℂ) ≠ 0 := by
    intro j k y hy h0
    have h1 := Z.coordChange_comp (i := j) (j := k) (k := j) y ⟨hy, hy.1⟩ (1 : ℂ)
    rw [h0, map_zero, Z.coordChange_self j y hy.1 (1 : ℂ)] at h1
    exact one_ne_zero h1.symm
  have hθsmooth : ∀ j y, y ∈ Z.baseSet j →
      ContMDiffAt 𝓘(ℝ, Fin n → ℂ)
        (𝓘(ℝ, Fin n → ℂ).prod 𝓘(ℝ, (Fin n → ℂ) [⋀^Fin 1]→L[ℝ] ℂ)) ∞
        (fun x ↦ Bundle.TotalSpace.mk' ((Fin n → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) x (θ j x)) y := by
    intro j y hy
    have hφy : ContMDiffAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℝ) ∞ (φ j) y :=
      (_hφ j y hy).contMDiffAt ((Z.isOpen_baseSet j).mem_nhds hy)
    have hψy : ContMDiffAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℂ) ∞
        (fun x ↦ (φ j x : ℂ)) y :=
      Complex.ofRealCLM.contDiff.contMDiff.contMDiffAt.comp y hφy
    have hψy' : ContMDiffAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℂ) (∞ + 1)
        (fun x ↦ (φ j x : ℂ)) y := hψy.of_le (by simp)
    have hd := hψy'.contMDiffAt_totalSpaceMk_mvfderiv
    let α : TauCeti.RoughForm 𝓘(ℝ, Fin n → ℂ) Y ℂ 1 :=
      TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘(ℝ, Fin n → ℂ) (fun x ↦ (φ j x : ℂ)))
    have hα : ContMDiffAt 𝓘(ℝ, Fin n → ℂ)
        (𝓘(ℝ, Fin n → ℂ).prod 𝓘(ℝ, (Fin n → ℂ) [⋀^Fin 1]→L[ℝ] ℂ)) ∞
        (fun x ↦ Bundle.TotalSpace.mk' ((Fin n → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) x (α x)) y := by
      simp_rw [α, TauCeti.mextDeriv_ofFunction]
      exact (TauCeti.contMDiffAt_ofSubsingleton_iff).2 hd
    have hJα : ContMDiffAt 𝓘(ℝ, Fin n → ℂ)
        (𝓘(ℝ, Fin n → ℂ).prod 𝓘(ℝ, (Fin n → ℂ) [⋀^Fin 1]→L[ℝ] ℂ)) ∞
        (fun x ↦ Bundle.TotalSpace.mk' ((Fin n → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) x
          ((J.toEndomorphism x).alternatingDerivation (α x))) y := by
      rw [← contMDiffWithinAt_univ]
      exact (J.toEndomorphism.contMDiff y).contMDiffWithinAt.alternatingDerivation_form
        hα.contMDiffWithinAt
    have hθeq : ∀ x, θ j x =
        (2 : ℂ)⁻¹ • (α x - Complex.I • (J.toEndomorphism x).alternatingDerivation (α x)) := by
      intro x
      change ((J.toEndomorphism x).typeProjection 1 0) (α x) = _
      rw [ContinuousLinearMap.typeProjection_one_zero]
      simp
    simp_rw [hθeq]
    rw [contMDiffAt_continuousAlternatingMap_bundle] at hα hJα ⊢
    refine ⟨contMDiffAt_id, ?_⟩
    have hin : ∀ x, ContinuousAlternatingMap.inCoordinates (Fin n → ℂ) ℂ y x y x
        ((2 : ℂ)⁻¹ • (α x - Complex.I • (J.toEndomorphism x).alternatingDerivation (α x))) =
        (2 : ℂ)⁻¹ • (ContinuousAlternatingMap.inCoordinates (Fin n → ℂ) ℂ y x y x (α x) -
          Complex.I • ContinuousAlternatingMap.inCoordinates (Fin n → ℂ) ℂ y x y x
            ((J.toEndomorphism x).alternatingDerivation (α x))) := by
      intro x
      ext v
      simp [ContinuousAlternatingMap.inCoordinates]
    simp_rw [hin]
    exact (contDiff_const_smul (2 : ℂ)⁻¹).comp_contMDiffAt
      (hα.2.sub ((contDiff_const_smul Complex.I).comp_contMDiffAt hJα.2))
  have hθchange : ∀ j k y, y ∈ Z.baseSet j ∩ Z.baseSet k →
      θ j y - θ k y =
        TauCeti.mlogDeriv 𝓘(ℝ, Fin n → ℂ) (fun x ↦ Z.coordChange j k x (1 : ℂ)) y := by
    intro j k y hy
    set g : Y → ℂ := fun x ↦ Z.coordChange j k x (1 : ℂ)
    have hgne : g y ≠ 0 := hg_ne_zero j k y hy
    have hgC : MDifferentiableAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, ℂ) g y :=
      (hg_smoothC j k y hy).mdifferentiableAt (by simp)
    have hgR : MDifferentiableAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℂ) g y :=
      (hg_smoothR j k y hy).mdifferentiableAt (by simp)
    have hφj : MDifferentiableAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℝ) (φ j) y :=
      ((_hφ j y hy.1).contMDiffAt ((Z.isOpen_baseSet j).mem_nhds hy.1)).mdifferentiableAt (by simp)
    have hφk : MDifferentiableAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℝ) (φ k) y :=
      ((_hφ k y hy.2).contMDiffAt ((Z.isOpen_baseSet k).mem_nhds hy.2)).mdifferentiableAt (by simp)
    have hdg_smul : ∀ v : TangentSpace 𝓘(ℝ, Fin n → ℂ) y,
        mvfderiv 𝓘(ℝ, Fin n → ℂ) g y (J.toEndomorphism y v) =
          Complex.I * mvfderiv 𝓘(ℝ, Fin n → ℂ) g y v := by
      intro v
      let v' : Fin n → ℂ := v
      have hJ : J.toEndomorphism y v = (Complex.I • v' : Fin n → ℂ) := by
        rw [TauCeti.SmoothAlmostComplexStructure.toEndomorphism_ofComplexManifold]
        rfl
      have h1 : mvfderiv 𝓘(ℝ, Fin n → ℂ) g y (J.toEndomorphism y v) =
          mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, ℂ) g y (Complex.I • v') := by
        rw [hJ]
        exact (mvfderiv_apply_eq_mfderiv_apply g y _).trans
          (hgC.mfderiv_modelWithCornersSelf_restrictScalars_apply ℝ (Complex.I • v'))
      have h2 : mvfderiv 𝓘(ℝ, Fin n → ℂ) g y v =
          mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, ℂ) g y v' :=
        (mvfderiv_apply_eq_mfderiv_apply g y v).trans
          (hgC.mfderiv_modelWithCornersSelf_restrictScalars_apply ℝ v')
      rw [← smul_eq_mul, h1, h2]
      exact map_smul (mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, ℂ) g y) Complex.I v'
    have hlog_fderiv : HasFDerivAt (fun z : ℂ ↦ Real.log (‖z‖ ^ 2))
        ((‖g y‖ ^ 2)⁻¹ • (2 • innerSL ℝ (g y))) (g y) := by
      have hsq : HasFDerivAt (fun z : ℂ ↦ ‖z‖ ^ 2) (2 • innerSL ℝ (g y)) (g y) := by
        simpa [fderiv_norm_sq] using
          ((contDiff_norm_sq ℝ (E := ℂ) (n := 1)).differentiable one_ne_zero (g y)).hasFDerivAt
      have hpos : ‖g y‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hgne)
      exact (Real.hasDerivAt_log hpos).comp_hasFDerivAt (g y) hsq
    have hdiff_ev : (fun x ↦ φ j x - φ k x) =ᶠ[𝓝 y] (fun x ↦ Real.log (‖g x‖ ^ 2)) := by
      filter_upwards [((Z.isOpen_baseSet j).inter (Z.isOpen_baseSet k)).mem_nhds hy] with x hx
      exact _hchange j k x hx
    have hd_sub : ∀ v : TangentSpace 𝓘(ℝ, Fin n → ℂ) y,
        mvfderiv 𝓘(ℝ, Fin n → ℂ) (fun x ↦ (φ j x : ℂ)) y v -
          mvfderiv 𝓘(ℝ, Fin n → ℂ) (fun x ↦ (φ k x : ℂ)) y v =
          (g y)⁻¹ * mvfderiv 𝓘(ℝ, Fin n → ℂ) g y v +
            conj ((g y)⁻¹ * mvfderiv 𝓘(ℝ, Fin n → ℂ) g y v) := by
      intro v
      have h1 : mvfderiv 𝓘(ℝ, Fin n → ℂ) (fun x ↦ (φ j x : ℂ)) y v =
          ((mvfderiv 𝓘(ℝ, Fin n → ℂ) (φ j) y v : ℝ) : ℂ) :=
        Complex.ofRealCLM.mvfderiv_comp_apply hφj v
      have h2 : mvfderiv 𝓘(ℝ, Fin n → ℂ) (fun x ↦ (φ k x : ℂ)) y v =
          ((mvfderiv 𝓘(ℝ, Fin n → ℂ) (φ k) y v : ℝ) : ℂ) :=
        Complex.ofRealCLM.mvfderiv_comp_apply hφk v
      have hsub_real : mvfderiv 𝓘(ℝ, Fin n → ℂ) (φ j) y v -
          mvfderiv 𝓘(ℝ, Fin n → ℂ) (φ k) y v =
          mvfderiv 𝓘(ℝ, Fin n → ℂ) (fun x ↦ φ j x - φ k x) y v := by
        show mvfderiv 𝓘(ℝ, Fin n → ℂ) (φ j) y v - mvfderiv 𝓘(ℝ, Fin n → ℂ) (φ k) y v =
          mvfderiv 𝓘(ℝ, Fin n → ℂ) (φ j - φ k) y v
        simp only [mvfderiv_apply_eq_mfderiv_apply]
        rw [(hφj.hasMFDerivAt.sub hφk.hasMFDerivAt).mfderiv]
        rfl
      have hcomp := TauCeti.mvfderiv_comp_apply_of_differentiableAt
        hlog_fderiv.differentiableAt hgR v
      rw [h1, h2, ← Complex.ofReal_sub, hsub_real, hdiff_ev.mvfderiv_eq,
        show (fun x ↦ Real.log (‖g x‖ ^ 2)) = (fun z : ℂ ↦ Real.log (‖z‖ ^ 2)) ∘ g from rfl,
        hcomp, hlog_fderiv.fderiv]
      simp only [smul_apply, innerSL_apply_apply, Complex.inner, smul_eq_mul, nsmul_eq_mul,
        Nat.cast_ofNat]
      set w := mvfderiv 𝓘(ℝ, Fin n → ℂ) g y v
      have hnorm : (‖g y‖ ^ 2 : ℝ) = Complex.normSq (g y) := (Complex.normSq_eq_norm_sq (g y)).symm
      have hre : (‖g y‖ ^ 2)⁻¹ * (2 * (w * conj (g y)).re) = 2 * ((g y)⁻¹ * w).re := by
        rw [hnorm, Complex.inv_def, mul_comm (conj (g y)) _, mul_assoc,
          Complex.re_ofReal_mul, mul_comm (conj (g y)) w]
        ring
      rw [hre, ← Complex.add_conj]
    ext v
    have hθ_apply : ∀ i (u : TangentSpace 𝓘(ℝ, Fin n → ℂ) y),
        θ i y (fun _ ↦ u) = (2 : ℂ)⁻¹ *
          (mvfderiv 𝓘(ℝ, Fin n → ℂ) (fun x ↦ (φ i x : ℂ)) y u -
            Complex.I * mvfderiv 𝓘(ℝ, Fin n → ℂ) (fun x ↦ (φ i x : ℂ)) y (J.toEndomorphism y u)) := by
      intro i u
      change ((J.toEndomorphism y).typeProjection 1 0
        (TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘(ℝ, Fin n → ℂ)
          (fun x ↦ (φ i x : ℂ))) y)) (fun _ ↦ u) = _
      rw [ContinuousLinearMap.typeProjection_one_zero]
      simp only [LinearMap.smul_apply, LinearMap.sub_apply, one_apply_eq_self,
        ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply,
        ContinuousLinearMap.alternatingDerivation_apply, Fin.sum_univ_one,
        TauCeti.mextDeriv_ofFunction, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
        smul_eq_mul, Function.update_self]
    let u : TangentSpace 𝓘(ℝ, Fin n → ℂ) y := v 0
    have hv_eq : v = fun _ ↦ u := funext fun i ↦ congrArg v (Subsingleton.elim i 0)
    rw [ContinuousAlternatingMap.sub_apply, hv_eq, hθ_apply j u, hθ_apply k u,
      TauCeti.mlogDeriv_apply]
    have h0 := hd_sub u
    have hI := hd_sub (J.toEndomorphism y u)
    rw [hdg_smul u] at hI
    have hI' : (g y)⁻¹ * (Complex.I * mvfderiv 𝓘(ℝ, Fin n → ℂ) g y u) +
        conj ((g y)⁻¹ * (Complex.I * mvfderiv 𝓘(ℝ, Fin n → ℂ) g y u)) =
        Complex.I * ((g y)⁻¹ * mvfderiv 𝓘(ℝ, Fin n → ℂ) g y u) -
          Complex.I * conj ((g y)⁻¹ * mvfderiv 𝓘(ℝ, Fin n → ℂ) g y u) := by
      rw [mul_left_comm, map_mul, map_mul, Complex.conj_I]
      ring
    rw [hI'] at hI
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (2 : ℂ)⁻¹ * h0 - (2 : ℂ)⁻¹ * Complex.I * hI -
      (2 : ℂ)⁻¹ * ((g y)⁻¹ * mvfderiv 𝓘(ℝ, Fin n → ℂ) g y u -
        conj ((g y)⁻¹ * mvfderiv 𝓘(ℝ, Fin n → ℂ) g y u)) * hI2
  have hθagree : ∀ j k y, y ∈ Z.baseSet j ∩ Z.baseSet k →
      TauCeti.mextDeriv (θ j) y = TauCeti.mextDeriv (θ k) y := by
    intro j k y hy
    set g : Y → ℂ := fun x ↦ Z.coordChange j k x (1 : ℂ)
    have hev : ∀ᶠ x in 𝓝 y, θ j x = (θ k + TauCeti.mlogDeriv 𝓘(ℝ, Fin n → ℂ) g) x := by
      filter_upwards [((Z.isOpen_baseSet j).inter (Z.isOpen_baseSet k)).mem_nhds hy] with x hx
      have h := hθchange j k x hx
      simpa [Pi.add_apply] using eq_add_of_sub_eq' h
    rw [TauCeti.mextDeriv_congr_of_eventuallyEq hev]
    have hθk_diff : DifferentiableWithinAt ℝ ((θ k).inChartAt y)
        (range 𝓘(ℝ, Fin n → ℂ)) (extChartAt 𝓘(ℝ, Fin n → ℂ) y y) :=
      ((θ k).contDiffWithinAt_range_inChartAt_of_contMDiffAt
        (hθsmooth k y hy.2)).differentiableWithinAt (by simp)
    have hg_smooth' : ContMDiffAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℂ) (∞ + 1) g y :=
      (hg_smoothR j k y hy).of_le (by simp)
    have hlog_smooth : ContMDiffAt 𝓘(ℝ, Fin n → ℂ)
        (𝓘(ℝ, Fin n → ℂ).prod 𝓘(ℝ, (Fin n → ℂ) [⋀^Fin 1]→L[ℝ] ℂ)) ∞
        (fun x ↦ Bundle.TotalSpace.mk' ((Fin n → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) x
          (TauCeti.mlogDeriv 𝓘(ℝ, Fin n → ℂ) g x)) y :=
      TauCeti.contMDiffAt_mlogDeriv hg_smooth' (hg_ne_zero j k y hy)
    have hlog_diff : DifferentiableWithinAt ℝ ((TauCeti.mlogDeriv 𝓘(ℝ, Fin n → ℂ) g).inChartAt y)
        (range 𝓘(ℝ, Fin n → ℂ)) (extChartAt 𝓘(ℝ, Fin n → ℂ) y y) :=
      ((TauCeti.mlogDeriv 𝓘(ℝ, Fin n → ℂ) g).contDiffWithinAt_range_inChartAt_of_contMDiffAt
        hlog_smooth).differentiableWithinAt (by simp)
    rw [TauCeti.mextDeriv_add hθk_diff hlog_diff,
      TauCeti.mextDeriv_mlogDeriv_apply ((hg_smoothR j k y hy).of_le (by simp)) (hg_ne_zero j k y hy),
      add_zero]
  exact ⟨hθsmooth, hθchange, hθagree⟩

end HodgeAtoms
