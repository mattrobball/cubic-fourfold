module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.dolbeault_sheaf_complex
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.LineBundle.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.canonical_sheaf_analytification.holomorphic_forms_exterior_power.wedge_alternating
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.canonical_sheaf_analytification.holomorphic_forms_exterior_power.wedge_alternating.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.local_dolbeault_exactness.holomorphic_augmentation.kernel_to_holomorphic.analytic_of_complex_linear_ext_deriv
import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.ComplexManifold
import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.canonical_sheaf_analytification.holomorphic_forms_exterior_power.chart_frame
import TauCeti.Geometry.Manifold.ModelWithCorners.RestrictScalars.Tangent.CoordChange
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Bundle
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.dolbeault_sheaf_complex.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.dolbeault_sheaf_complex.differential.api
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Geometry.Manifold.ModelWithCorners.RestrictScalars.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Basic

public section

open CategoryTheory TopologicalSpace Opposite
open scoped Manifold ContDiff HodgeAtoms.ExteriorPower TauCeti.ComplexManifold

/-- Flat-chart analyticity of a pullback: if a smooth `(p,0)`-type form on an
open of a complex manifold has `(p+1,0)`-type exterior derivative, then its
pullback by a holomorphic chart inverse, evaluated on a fixed tuple, is
complex-analytic on the chart target. -/
private theorem HodgeAtoms.pullbackChartAnalytic {n p : ℕ} {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) Y] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y] {U : Opens Y} (x : ↥U)
    (φ : TauCeti.SmoothForm 𝓘(ℝ, Fin n → ℂ) ↥U ℂ p)
    (hφ : ∀ y, (φ.1 y).IsOfType (Complex.I • ContinuousLinearMap.id ℝ (Fin n → ℂ)) p 0)
    (hdφ : ∀ y, (TauCeti.mextDeriv φ.1 y).IsOfType
      (Complex.I • ContinuousLinearMap.id ℝ (Fin n → ℂ)) (p + 1) 0)
    (v : Fin p → (Fin n → ℂ)) :
    AnalyticOnNhd ℂ (fun z => TauCeti.mpullback 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ)
      (extChartAt 𝓘(ℂ, Fin n → ℂ) x).symm φ.1 z v)
      (extChartAt 𝓘(ℂ, Fin n → ℂ) x).target := by
  let e := extChartAt 𝓘(ℂ, Fin n → ℂ) x
  let g : (Fin n → ℂ) → ↥U := e.symm
  let Aform : (Fin n → ℂ) → (Fin n → ℂ) [⋀^Fin p]→L[ℝ] ℂ :=
    TauCeti.mpullback 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) g φ.1
  have hgℂ : ∀ z ∈ e.target, ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω g z :=
    fun z hz => ((contMDiffOn_extChartAt_symm (I := 𝓘(ℂ, Fin n → ℂ)) x) z hz).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓘(ℂ, Fin n → ℂ)) x).mem_nhds hz)
  have hgℝ : ∀ z ∈ e.target, ContMDiffAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) 2 g z := by
    intro z hz
    have h := ((hgℂ z hz).of_le (show (2 : WithTop ℕ∞) ≤ ω by simp)).restrictScalars ℝ
    simpa only [modelWithCornersSelf_restrictScalars] using h
  have hβsm : ∀ y : ↥U, ContMDiffAt 𝓘(ℝ, Fin n → ℂ)
      (𝓘(ℝ, Fin n → ℂ).prod 𝓘(ℝ, (Fin n → ℂ) [⋀^Fin p]→L[ℝ] ℂ)) 1
      (fun y => Bundle.TotalSpace.mk' ((Fin n → ℂ) [⋀^Fin p]→L[ℝ] ℂ) y (φ.1 y)) y :=
    fun y => (φ.contMDiff y).of_le (by simp)
  have hdgℝ : ∀ z ∈ e.target, ∀ w : Fin n → ℂ,
      mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) g z w =
        mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) g z w :=
    fun z hz w => ((hgℂ z hz).mdifferentiableAt (by simp)).mfderiv_modelWithCornersSelf_restrictScalars_apply (R := ℝ) w
  let βℂ : (y : ↥U) → (Fin n → ℂ) [⋀^Fin p]→L[ℂ] ℂ := fun y =>
    { toFun := φ.1 y
      map_update_add' := by
        intro _inst m i x z
        exact (φ.1 y).map_update_add' m i x z
      map_update_smul' := by
        intro inst m i c x
        have hinst : inst = instDecidableEqFin p := Subsingleton.elim _ _
        subst inst
        have key := (hφ y).map_update_smul (Function.update m i x) i c
        have hup : Function.update (Function.update m i x) i
            (c • Function.update m i x i) =
            Function.update m i (c • x) := by
          funext j
          by_cases hj : j = i <;> simp [hj]
        rw [hup] at key
        exact key
      cont := (φ.1 y).cont
      map_eq_zero_of_eq' := fun w i j h hij => (φ.1 y).map_eq_zero_of_eq' w i j h hij }
  have hβℂ : ∀ (y : ↥U) (w : Fin p → (Fin n → ℂ)), βℂ y w = φ.1 y w :=
    fun y w => rfl
  let Dℂ : (y : ↥U) → (Fin n → ℂ) [⋀^Fin (p + 1)]→L[ℂ] ℂ := fun y =>
    { toFun := TauCeti.mextDeriv φ.1 y
      map_update_add' := by
        intro _inst m i x z
        exact (TauCeti.mextDeriv φ.1 y).map_update_add' m i x z
      map_update_smul' := by
        intro inst m i c x
        have hinst : inst = instDecidableEqFin (p + 1) := Subsingleton.elim _ _
        subst inst
        have key := (hdφ y).map_update_smul (Function.update m i x) i c
        have hup : Function.update (Function.update m i x) i
            (c • Function.update m i x i) =
            Function.update m i (c • x) := by
          funext j
          by_cases hj : j = i <;> simp [hj]
        rw [hup] at key
        exact key
      cont := (TauCeti.mextDeriv φ.1 y).cont
      map_eq_zero_of_eq' := fun w i j h hij => (TauCeti.mextDeriv φ.1 y).map_eq_zero_of_eq' w i j h hij }
  have hDℂ : ∀ (y : ↥U) (w : Fin (p + 1) → (Fin n → ℂ)),
      Dℂ y w = TauCeti.mextDeriv φ.1 y w :=
    fun y w => rfl
  have htupleℂ : ∀ {k : ℕ} (z : Fin n → ℂ) (i : Fin k) (w : Fin k → (Fin n → ℂ)) (c : ℂ),
      (fun j => mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) g z
          ((Function.update w i (c • w i)) j)) =
        Function.update (fun j => mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) g z (w j)) i
          (c • mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) g z (w i)) := by
    intro k z i w c
    funext j
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self]
      exact map_smul _ _ _
    · rw [Function.update_of_ne hj, Function.update_of_ne hj]
  have hAdiff : ∀ z ∈ e.target, DifferentiableAt ℝ Aform z := by
    intro z hz
    have hTot := (hβsm (g z)).mpullback_form (hgℝ z hz) (by norm_num)
    have hsnd2 := (Bundle.contMDiffAt_totalSpace_iff.mp hTot).2
    have hsnd : ContMDiffAt 𝓘(ℝ, Fin n → ℂ)
        𝓘(ℝ, (Fin n → ℂ) [⋀^Fin p]→L[ℝ] ℂ) 1 Aform z := by
      refine hsnd2.congr_of_eventuallyEq ?_
      filter_upwards with y
      ext v
      show TauCeti.mpullback 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) g φ.1 y v = _
      simp
      rfl
    exact (hsnd.mdifferentiableAt (by simp)).differentiableAt
  have hAform_apply : ∀ z ∈ e.target, ∀ w : Fin p → (Fin n → ℂ),
      Aform z w = βℂ (g z) (fun j => mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) g z (w j)) := by
    intro z hz w
    calc Aform z w = φ.1 (g z) (fun j => mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) g z (w j)) :=
          TauCeti.mpullback_apply g φ.1 z w
      _ = βℂ (g z) (fun j => mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) g z (w j)) := by
          show φ.1 (g z) (fun j => mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) g z (w j)) =
            φ.1 (g z) (fun j => mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) g z (w j))
          congr 1
          funext j
          exact hdgℝ z hz (w j)
  have hAlin : ∀ z ∈ e.target, ∀ (i : Fin p) (w : Fin p → (Fin n → ℂ)) (c : ℂ),
      Aform z (Function.update w i (c • w i)) = c • Aform z w := by
    intro z hz i w c
    rw [hAform_apply z hz, hAform_apply z hz, htupleℂ z i w c]
    calc βℂ (g z) (Function.update
          (fun j => mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) g z (w j)) i
          (c • mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) g z (w i)))
        = c • βℂ (g z) (Function.update
            (fun j => mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) g z (w j)) i
            (mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) g z (w i))) :=
          (βℂ (g z)).map_update_smul _ i c _
      _ = c • βℂ (g z) (fun j => mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) g z (w j)) := by
          congr 1
          congr 1
          exact Function.update_eq_self i _
  have hExt : ∀ z ∈ e.target, extDeriv Aform z =
      TauCeti.mpullback 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) g (TauCeti.mextDeriv φ.1) z := by
    intro z hz
    have h1 := TauCeti.mpullback_mextDeriv_at (hgℝ z hz) (hβsm (g z))
    have h2 : TauCeti.mextDeriv
        (TauCeti.mpullback 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) g φ.1) z =
        extDeriv Aform z :=
      TauCeti.mextDeriv_eq_extDeriv _ _
    exact h2.symm.trans h1.symm
  have hDform_apply : ∀ z ∈ e.target, ∀ w : Fin (p + 1) → (Fin n → ℂ),
      extDeriv Aform z w =
        Dℂ (g z) (fun j => mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) g z (w j)) := by
    intro z hz w
    calc extDeriv Aform z w =
          TauCeti.mextDeriv φ.1 (g z)
            (fun j => mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) g z (w j)) := by
          rw [hExt z hz]
          exact TauCeti.mpullback_apply g (TauCeti.mextDeriv φ.1) z w
      _ = Dℂ (g z) (fun j => mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) g z (w j)) := by
          show TauCeti.mextDeriv φ.1 (g z)
              (fun j => mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) g z (w j)) =
            TauCeti.mextDeriv φ.1 (g z)
              (fun j => mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) g z (w j))
          congr 1
          funext j
          exact hdgℝ z hz (w j)
  have hDlin : ∀ z ∈ e.target, ∀ (i : Fin (p + 1)) (w : Fin (p + 1) → (Fin n → ℂ)) (c : ℂ),
      extDeriv Aform z (Function.update w i (c • w i)) = c • extDeriv Aform z w := by
    intro z hz i w c
    rw [hDform_apply z hz, hDform_apply z hz, htupleℂ z i w c]
    calc Dℂ (g z) (Function.update
          (fun j => mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) g z (w j)) i
          (c • mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) g z (w i)))
        = c • Dℂ (g z) (Function.update
            (fun j => mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) g z (w j)) i
            (mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) g z (w i))) :=
          (Dℂ (g z)).map_update_smul _ i c _
      _ = c • Dℂ (g z) (fun j => mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) g z (w j)) := by
          congr 1
          congr 1
          exact Function.update_eq_self i _
  exact HodgeAtoms.analyticOnNhd_of_complexLinear_extDeriv
    (isOpen_extChartAt_target (I := 𝓘(ℂ, Fin n → ℂ)) x) hAdiff hAlin hDlin v

/-- Reconstruction of a holomorphic bundle coordinate from chart analyticity:
if the alternating evaluations of a section, read in a chart, agree with an
analytic flat form, then the section coordinate is holomorphic at the centre. -/
private theorem HodgeAtoms.coordContMDiffAt {n p : ℕ} {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) Y] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y] {U : Opens Y} (x : ↥U)
    {ι : Type} {Z : VectorBundleCore ℂ Y (⋀[ℂ]^p ((Fin n → ℂ) →L[ℂ] ℂ)) ι}
    [Z.IsContMDiff 𝓘(ℂ, Fin n → ℂ) ω]
    (hcoord : ∀ (a b : Y), b ∈ (chartAt (Fin n → ℂ) a).source →
      ∀ w : ⋀[ℂ]^p ((Fin n → ℂ) →L[ℂ] ℂ),
        HodgeAtoms.exteriorCotangentToAlternating p ((Z.localTrivAt a) ⟨b, w⟩).2 =
          (HodgeAtoms.exteriorCotangentToAlternating p w).compContinuousLinearMap
            (tangentCoordChange 𝓘(ℂ, Fin n → ℂ) a b b))
    (βf : ↥U → (Fin p → (Fin n → ℂ)) → ℂ)
    (wZ : (y : ↥U) → Z.Fiber (y : Y))
    (hwZ : ∀ (y : ↥U) (v : Fin p → (Fin n → ℂ)),
      HodgeAtoms.exteriorCotangentToAlternating p (wZ y) v = βf y v)
    (Aform : (Fin n → ℂ) → (Fin n → ℂ) [⋀^Fin p]→L[ℝ] ℂ)
    (hAform : ∀ z ∈ (extChartAt 𝓘(ℂ, Fin n → ℂ) x).target, ∀ w : Fin p → (Fin n → ℂ),
      Aform z w = βf ((extChartAt 𝓘(ℂ, Fin n → ℂ) x).symm z)
        (fun j => mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ)
          (extChartAt 𝓘(ℂ, Fin n → ℂ) x).symm z (w j)))
    (han : ∀ v : Fin p → (Fin n → ℂ), AnalyticOnNhd ℂ (fun z => Aform z v)
      (extChartAt 𝓘(ℂ, Fin n → ℂ) x).target) :
    ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, ⋀[ℂ]^p ((Fin n → ℂ) →L[ℂ] ℂ)) ω
      (fun y : ↥U => ((Z.localTrivAt (x : Y)) ⟨(y : Y), wZ y⟩).2) x := by
  let e := extChartAt 𝓘(ℂ, Fin n → ℂ) x
  let g : (Fin n → ℂ) → ↥U := e.symm
  let L := HodgeAtoms.exteriorCotangentToAlternating (𝕜 := ℂ) (E := Fin n → ℂ) p
  have hgℂ : ∀ z ∈ e.target, ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω g z :=
    fun z hz => ((contMDiffOn_extChartAt_symm (I := 𝓘(ℂ, Fin n → ℂ)) x) z hz).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓘(ℂ, Fin n → ℂ)) x).mem_nhds hz)
  have hdgℝ : ∀ z ∈ e.target, ∀ w : Fin n → ℂ,
      mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) g z w =
        mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) g z w :=
    fun z hz w => ((hgℂ z hz).mdifferentiableAt (by simp)).mfderiv_modelWithCornersSelf_restrictScalars_apply (R := ℝ) w
  have hderivEv : ∀ᶠ y : ↥U in nhds x, ∀ v : Fin n → ℂ,
      (tangentCoordChange 𝓘(ℂ, Fin n → ℂ) (x : Y) (y : Y) (y : Y)) v =
        mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) g (e y) v := by
    filter_upwards [
      TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
        (I := 𝓘(ℂ, Fin n → ℂ)) x,
      (isOpen_extChartAt_source (I := 𝓘(ℂ, Fin n → ℂ)) x).mem_nhds (mem_extChartAt_source x),
      continuous_subtype_val.continuousAt.preimage_mem_nhds
        ((chartAt (Fin n → ℂ) (x : Y)).open_source.mem_nhds
          (mem_chart_source (Fin n → ℂ) (x : Y)))] with y hev hyS hyY v
    have h1 : (tangentCoordChange 𝓘(ℂ, Fin n → ℂ) (x : Y) (y : Y) (y : Y)) v =
        ((trivializationAt (Fin n → ℂ) (TangentSpace 𝓘(ℂ, Fin n → ℂ) : Y → Type)
          (x : Y)).symmL ℂ (y : Y)) v :=
      DFunLike.congr_fun
        (TangentBundle.symmL_trivializationAt_eq_core (I := 𝓘(ℂ, Fin n → ℂ)) hyY).symm v
    have h2 : ((trivializationAt (Fin n → ℂ)
          (TangentSpace 𝓘(ℂ, Fin n → ℂ) : ↥U → Type) x).symmL ℂ y) v =
        ((trivializationAt (Fin n → ℂ) (TangentSpace 𝓘(ℂ, Fin n → ℂ) : Y → Type)
          (x : Y)).symmL ℂ (y : Y)) v := by
      have h3 := hev v
      rwa [TauCeti.Manifold.tangentSpaceOpenEquiv_apply] at h3
    have hy' : y ∈ (chartAt (Fin n → ℂ) x).source := by simpa using hyS
    have h4 : ((trivializationAt (Fin n → ℂ)
          (TangentSpace 𝓘(ℂ, Fin n → ℂ) : ↥U → Type) x).symmL ℂ y) v =
        mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) g (e y) v := by
      show ((trivializationAt (Fin n → ℂ)
          (TangentSpace 𝓘(ℂ, Fin n → ℂ) : ↥U → Type) x).symmL ℂ y) v =
        mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) (extChartAt 𝓘(ℂ, Fin n → ℂ) x).symm
          ((extChartAt 𝓘(ℂ, Fin n → ℂ) x) y) v
      rw [TangentBundle.symmL_trivializationAt (I := 𝓘(ℂ, Fin n → ℂ)) hy']
      simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ]
      rfl
    have h5 : mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) g (e y) v =
        mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) g (e y) v :=
      (hdgℝ (e y) (e.map_source hyS) v).symm
    exact h1.trans (h2.symm.trans (h4.trans h5))
  have hclaim : ∀ᶠ y : ↥U in nhds x, ∀ v : Fin p → (Fin n → ℂ),
      L (((Z.localTrivAt (x : Y)) ⟨(y : Y), wZ y⟩).2) v = Aform (e y) v := by
    filter_upwards [hderivEv,
      (isOpen_extChartAt_source (I := 𝓘(ℂ, Fin n → ℂ)) x).mem_nhds (mem_extChartAt_source x),
      continuous_subtype_val.continuousAt.preimage_mem_nhds
        ((chartAt (Fin n → ℂ) (x : Y)).open_source.mem_nhds
          (mem_chart_source (Fin n → ℂ) (x : Y)))] with y hdev hyS hyY v
    calc L (((Z.localTrivAt (x : Y)) ⟨(y : Y), wZ y⟩).2) v
        = βf y (fun j => (tangentCoordChange 𝓘(ℂ, Fin n → ℂ) (x : Y) (y : Y) (y : Y)) (v j)) := by
          rw [hcoord (x : Y) (y : Y) hyY (wZ y)]
          simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
          exact hwZ y _
      _ = βf y (fun j => mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) g (e y) (v j)) :=
          congrArg _ (funext fun j => hdev (v j))
      _ = βf (g (e y)) (fun j => mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) g (e y) (v j)) :=
          congrArg (fun z => βf z (fun j => mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) g (e y) (v j)))
            (e.left_inv hyS).symm
      _ = Aform (e y) v :=
          (hAform (e y) (e.map_source hyS) v).symm
  let b₀ := Pi.basisFun ℂ (Fin n)
  let Ψlin : (⋀[ℂ]^p ((Fin n → ℂ) →L[ℂ] ℂ)) →ₗ[ℂ] ((Fin p → Fin n) → ℂ) :=
    { toFun := fun w k => L w (fun j => b₀ (k j))
      map_add' := by
        intro w₁ w₂
        funext k
        simp only [map_add, ContinuousAlternatingMap.add_apply, Pi.add_apply]
      map_smul' := by
        intro c w
        funext k
        simp only [map_smul, ContinuousAlternatingMap.smul_apply, Pi.smul_apply,
          RingHom.id_apply] }
  have hΨinj : Function.Injective Ψlin := by
    intro w₁ w₂ h
    apply L.injective
    have hAlt : (L w₁).toAlternatingMap = (L w₂).toAlternatingMap := by
      apply Module.Basis.ext_alternating b₀
      intro v _hv
      exact congrFun h v
    ext u
    exact DFunLike.congr_fun hAlt u
  obtain ⟨Ψinv, hΨinv⟩ := LinearMap.exists_leftInverse_of_injective Ψlin
    (LinearMap.ker_eq_bot.mpr hΨinj)
  let ΨinvCLM : ((Fin p → Fin n) → ℂ) →L[ℂ] (⋀[ℂ]^p ((Fin n → ℂ) →L[ℂ] ℂ)) :=
    Ψinv.toContinuousLinearMap
  have hΨinvCLM : ∀ w, ΨinvCLM (Ψlin w) = w :=
    fun w => LinearMap.congr_fun hΨinv w
  let H : ↥U → ((Fin p → Fin n) → ℂ) :=
    fun y k => Aform (e y) (fun j => b₀ (k j))
  have hH : ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, (Fin p → Fin n) → ℂ) ω H x := by
    rw [contMDiffAt_pi_module_iff]
    intro k
    have hφ : ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, ℂ) ω
        (fun z => Aform z (fun j => b₀ (k j))) (e x) := by
      have hcd : ContDiffAt ℂ ω (fun z => Aform z (fun j => b₀ (k j))) (e x) :=
        ((han (fun j => b₀ (k j))).contDiffOn_of_completeSpace (n := ω)).contDiffAt
          ((isOpen_extChartAt_target (I := 𝓘(ℂ, Fin n → ℂ)) x).mem_nhds (mem_extChartAt_target x))
      exact hcd.contMDiffAt
    have he : ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω e x :=
      contMDiffAt_extChartAt (I := 𝓘(ℂ, Fin n → ℂ)) (x := x)
    exact hφ.comp x he
  have hcomp : ContMDiffAt 𝓘(ℂ, Fin n → ℂ)
      𝓘(ℂ, ⋀[ℂ]^p ((Fin n → ℂ) →L[ℂ] ℂ)) ω (ΨinvCLM ∘ H) x :=
    ΨinvCLM.contMDiff.contMDiffAt.comp x hH
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hclaim] with y hy
  show ((Z.localTrivAt (x : Y)) ⟨(y : Y), wZ y⟩).2 = ΨinvCLM (H y)
  rw [← hΨinvCLM (((Z.localTrivAt (x : Y)) ⟨(y : Y), wZ y⟩).2)]
  congr 1
  funext k
  exact hy (fun j => b₀ (k j))

/-- Given an evaluation morphism `e` agreeing pointwise with
`HodgeAtoms.holomorphicFormValue`, every `∂̄`-closed smooth `(p,0)` form is
in its image. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.local_dolbeault_exactness.holomorphic_augmentation.kernel_to_holomorphic"]
theorem HodgeAtoms.dolbeaultHolomorphicAugmentationKernelToHolomorphic
    (n p : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace (Fin n → ℂ) Y] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y] :
    let B := HodgeAtoms.holomorphicExteriorCotangentBundle n p
      (E := Fin n → ℂ) (by simp) Y
    let Z := B.1
    letI : Z.IsContMDiff (modelWithCornersSelf ℂ (Fin n → ℂ)) ω := ⟨B.2.1⟩
    let G := TauCeti.holomorphicSectionSheaf 𝓘(ℂ, Fin n → ℂ)
      (⋀[ℂ]^p ((Fin n → ℂ) →L[ℂ] ℂ)) Z.Fiber
    let D := HodgeAtoms.dolbeaultSheafComplex (E := Fin n → ℂ) Y p
    (eᵥ : G ⟶ D.X 0) →
    (∀ (U : Opens Y) (s : G.obj.obj (op U)) (x : U) (v : Fin p → (Fin n → ℂ)),
      ((eᵥ.hom.app (op U) s).val.val x v) =
        HodgeAtoms.holomorphicFormValue n p Y U s x v)
    → (∀ (U : Opens Y) (α : (D.X 0).obj.obj (op U)),
      (D.d 0 1).hom.app (op U) α = 0 → ∃ s, eᵥ.hom.app (op U) s = α)
 := by
  dsimp only
  let B := HodgeAtoms.holomorphicExteriorCotangentBundle n p (E := Fin n → ℂ) (by simp) Y
  let Z := B.1
  let : Z.IsContMDiff (modelWithCornersSelf ℂ (Fin n → ℂ)) ω := ⟨B.2.1⟩
  let G := TauCeti.holomorphicSectionSheaf 𝓘(ℂ, Fin n → ℂ)
    (⋀[ℂ]^p ((Fin n → ℂ) →L[ℂ] ℂ)) Z.Fiber
  let D := HodgeAtoms.dolbeaultSheafComplex (E := Fin n → ℂ) Y p
  intro eᵥ hev U α hα
  let J := TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) ↥U
  let β : J.typeForms (F := ℂ) p 0 := α
  have hβdbar : J.delBarType (F := ℂ) p 0 β = 0 := by
    have hd : D.d 0 1 =
        HodgeAtoms.dolbeaultSheafDifferential (E := Fin n → ℂ) Y p 0 :=
      HodgeAtoms.dolbeaultSheafComplex_d Y p 0
    have h2 : (HodgeAtoms.dolbeaultSheafDifferential (E := Fin n → ℂ) Y p 0).hom.app
        (op U) β = 0 := by
      rw [← hd]
      exact hα
    rw [HodgeAtoms.dolbeaultSheafDifferential_apply] at h2
    exact h2
  have hβform : β.1.IsOfType J p 0 := (J.mem_typeForms p 0 β.1).mp β.2
  have hdbar0 : (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold
      (Fin n → ℂ) ↥U).delBar β.1 = 0 := by
    have h := congrArg Subtype.val hβdbar
    rw [TauCeti.SmoothAlmostComplexStructure.coe_delBarType] at h
    simpa using h
  have hd_type : (TauCeti.mextDerivₗ 𝓘(ℝ, Fin n → ℂ) (p + 0) β.1).IsOfType J (p + 1) 0 := by
    have heq : TauCeti.mextDerivₗ 𝓘(ℝ, Fin n → ℂ) (p + 0) β.1 = J.del β.1 := by
      rw [TauCeti.SmoothAlmostComplexStructure.mextDerivₗ_eq_del_add_delBar_ofComplexManifold]
      simp only [hdbar0, add_zero]
      rfl
    rw [heq]
    exact hβform.del
  have htyPt : ∀ y : ↥U, (β.1.1 y).IsOfType
      (Complex.I • ContinuousLinearMap.id ℝ (Fin n → ℂ)) p 0 := by
    intro y
    have h := (TauCeti.SmoothForm.isOfType_iff_forall.mp hβform).2 y
    rwa [TauCeti.SmoothAlmostComplexStructure.toEndomorphism_ofComplexManifold] at h
  let βℂ : (y : ↥U) → (Fin n → ℂ) [⋀^Fin p]→L[ℂ] ℂ := fun y =>
    { toFun := β.1.1 y
      map_update_add' := by
        intro _inst m i x z
        exact (β.1.1 y).map_update_add' m i x z
      map_update_smul' := by
        intro inst m i c x
        have hinst : inst = instDecidableEqFin p := Subsingleton.elim _ _
        subst inst
        have key := (htyPt y).map_update_smul (Function.update m i x) i c
        have hup : Function.update (Function.update m i x) i
            (c • Function.update m i x i) =
            Function.update m i (c • x) := by
          funext j
          by_cases hj : j = i <;> simp [hj]
        rw [hup] at key
        exact key
      cont := (β.1.1 y).cont
      map_eq_zero_of_eq' := fun v i j h hij => (β.1.1 y).map_eq_zero_of_eq' v i j h hij }
  have hβℂ : ∀ (y : ↥U) (v : Fin p → (Fin n → ℂ)), βℂ y v = β.1.1 y v :=
    fun y v => rfl
  let L := HodgeAtoms.exteriorCotangentToAlternating (𝕜 := ℂ) (E := Fin n → ℂ) p
  let wZ : (y : ↥U) → Z.Fiber (y : Y) := fun y => L.symm (βℂ y)
  have hwZ : ∀ (y : ↥U) (v : Fin p → (Fin n → ℂ)), L (wZ y) v = β.1.1 y v := by
    intro y v
    show L (L.symm (βℂ y)) v = β.1.1 y v
    rw [LinearEquiv.apply_symm_apply, hβℂ]
  have hcoord : ∀ (a b : Y), b ∈ (chartAt (Fin n → ℂ) a).source →
      ∀ w : ⋀[ℂ]^p ((Fin n → ℂ) →L[ℂ] ℂ),
        HodgeAtoms.exteriorCotangentToAlternating p ((Z.localTrivAt a) ⟨b, w⟩).2 =
          (HodgeAtoms.exteriorCotangentToAlternating p w).compContinuousLinearMap
            (tangentCoordChange 𝓘(ℂ, Fin n → ℂ) a b b) := by
    intro a b hb w
    let M : ModelWithCorners ℂ (Fin n → ℂ) (Fin n → ℂ) := 𝓘(ℂ, Fin n → ℂ)
    let P := Bundle.ContinuousLinearMap.vectorPrebundle (RingHom.id ℂ) (Fin n → ℂ)
      (TangentSpace M : Y → Type) ℂ (fun _ : Y => ℂ)
    have hbP : b ∈ (P.pretrivializationAt a).baseSet := ⟨hb, Set.mem_univ b⟩
    change HodgeAtoms.exteriorCotangentToAlternating p ((Z.localTrivAt a) ⟨b, w⟩).2 = _
    rw [B.2.2.2.2.2.2.2.2.2.1 a b hbP w]
    change HodgeAtoms.exteriorCotangentToAlternating p (LinearMap.toContinuousLinearMap
      (exteriorPower.map p (P.coordChange (P.pretrivialization_mem_atlas b)
        (P.pretrivialization_mem_atlas a) b).toLinearMap) w) = _
    rw [LinearMap.coe_toContinuousLinearMap']
    have hd : (show (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) from
        (trivializationAt (Fin n → ℂ) (TangentSpace M : Y → Type) a).symmL ℂ b) =
        tangentCoordChange M a b b :=
      TangentBundle.symmL_trivializationAt_eq_core (I := M) hb
    rw [← hd]
    exact HodgeAtoms.exteriorPairing_preferredCoordChange p (Fin n → ℂ) Y a b hb w
  have htyPtD : ∀ y : ↥U, (TauCeti.mextDeriv β.1.1 y).IsOfType
      (Complex.I • ContinuousLinearMap.id ℝ (Fin n → ℂ)) (p + 1) 0 := by
    intro y
    have h := (TauCeti.SmoothForm.isOfType_iff_forall.mp hd_type).2 y
    rw [TauCeti.SmoothAlmostComplexStructure.toEndomorphism_ofComplexManifold] at h
    have hcoe : (TauCeti.mextDerivₗ 𝓘(ℝ, Fin n → ℂ) (p + 0) β.1).1 y =
        TauCeti.mextDeriv β.1.1 y :=
      congrFun (TauCeti.mextDerivₗ_apply 𝓘(ℝ, Fin n → ℂ) (p + 0) β.1) y
    rwa [hcoe] at h
  let secTot : ↥U → Bundle.TotalSpace (⋀[ℂ]^p ((Fin n → ℂ) →L[ℂ] ℂ)) Z.Fiber :=
    fun y => Bundle.TotalSpace.mk' _ (y : Y) (wZ y)
  have hsec : ContMDiff 𝓘(ℂ, Fin n → ℂ)
      (𝓘(ℂ, Fin n → ℂ).prod 𝓘(ℂ, ⋀[ℂ]^p ((Fin n → ℂ) →L[ℂ] ℂ))) ω secTot := by
    intro x
    have hcoordAt : ContMDiffAt 𝓘(ℂ, Fin n → ℂ)
        𝓘(ℂ, ⋀[ℂ]^p ((Fin n → ℂ) →L[ℂ] ℂ)) ω
        (fun y : ↥U => ((Z.localTrivAt (x : Y)) ⟨(y : Y), wZ y⟩).2) x := by
      let e := extChartAt 𝓘(ℂ, Fin n → ℂ) x
      let g : (Fin n → ℂ) → ↥U := e.symm
      let Aform : (Fin n → ℂ) → (Fin n → ℂ) [⋀^Fin p]→L[ℝ] ℂ :=
        TauCeti.mpullback 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) g β.1.1
      have han : ∀ v : Fin p → (Fin n → ℂ),
          AnalyticOnNhd ℂ (fun z => Aform z v) e.target :=
        fun v => HodgeAtoms.pullbackChartAnalytic x β.1 htyPt htyPtD v
      exact HodgeAtoms.coordContMDiffAt x hcoord (fun y => β.1.1 y) wZ hwZ Aform
        (fun z _hz w => TauCeti.mpullback_apply g β.1.1 z w) han
    refine Bundle.contMDiffAt_totalSpace_iff.mpr ⟨?_, ?_⟩
    · show ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω
        (fun y : ↥U => (y : Y)) x
      exact contMDiff_subtype_val (I := 𝓘(ℂ, Fin n → ℂ)) (n := ω) x
    · exact hcoordAt
  refine ⟨TauCeti.holomorphicSectionSheaf.ofContMDiff wZ hsec, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  funext y
  ext v
  show ((eᵥ.hom.app (op U)
    (TauCeti.holomorphicSectionSheaf.ofContMDiff wZ hsec)).val.val y v) = α.val.val y v
  rw [hev U _ y v]
  exact (congrArg (fun f => f v)
    ((HodgeAtoms.holomorphicFormValue_apply n p Y U
      (TauCeti.holomorphicSectionSheaf.ofContMDiff wZ hsec) y).trans
      (congrArg L (TauCeti.holomorphicSectionSheaf.ofContMDiff_apply wZ hsec y)))).trans
    (hwZ y v)


end
