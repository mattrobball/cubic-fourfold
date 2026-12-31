module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.closed_forms_of_type_pq
public import TauCeti.Geometry.Manifold.DeRham.ComplexCoefficients

@[expose] public section

open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Compatible local exact forms of type (1,1) give a global closed form of that type. -/
@[blueprint "glue_local_closed_one_one"]
theorem exists_closedOneOne_of_local_exteriorDerivatives {n : ℕ} (Y : Type) [TopologicalSpace Y] [T2Space Y]
    [SecondCountableTopology Y] [ChartedSpace (Fin n → ℂ) Y] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y]
    [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ Y]
    {ι : Type} (W : ι → Set Y) (_hW : ∀ j, IsOpen (W j)) (_hcover : ∀ y, ∃ j, y ∈ W j)
    (θ : ι → TauCeti.RoughForm 𝓘(ℝ, Fin n → ℂ) Y ℂ 1)
    (_hsmooth : ∀ j y, y ∈ W j →
      ContMDiffAt 𝓘(ℝ, Fin n → ℂ)
        (𝓘(ℝ, Fin n → ℂ).prod 𝓘(ℝ, (Fin n → ℂ) [⋀^Fin 1]→L[ℝ] ℂ)) ∞
        (fun x ↦ Bundle.TotalSpace.mk' ((Fin n → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) x (θ j x)) y)
    (_hagree : ∀ j k y, y ∈ W j ∩ W k →
      TauCeti.mextDeriv (θ j) y = TauCeti.mextDeriv (θ k) y)
    (_htype : ∀ j y, y ∈ W j → (TauCeti.mextDeriv (θ j) y).IsOfType
      ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) Y).toEndomorphism y) 1 1) :
    ∃ (Ω : TauCeti.complexClosedForms 𝓘(ℝ, Fin n → ℂ) Y (1 + 1))
      (η : closedFormsOfTypePQ (E := Fin n → ℂ) Y 1 1),
      η.1.1 = Ω.1 ∧
      ∀ j y, y ∈ W j → TauCeti.mextDeriv (θ j) y = Ω.1.1 y := by
  classical
  choose j hj using _hcover
  let g : TauCeti.RoughForm 𝓘(ℝ, Fin n → ℂ) Y ℂ (1 + 1) :=
    fun y ↦ TauCeti.mextDeriv (θ (j y)) y
  have hg (k : ι) (y : Y) (hy : y ∈ W k) : g y = TauCeti.mextDeriv (θ k) y :=
    _hagree (j y) k y ⟨hj y, hy⟩
  have hlocal (k : ι) : ContMDiffOn 𝓘(ℝ, Fin n → ℂ)
      (𝓘(ℝ, Fin n → ℂ).prod 𝓘(ℝ, (Fin n → ℂ) [⋀^Fin (1 + 1)]→L[ℝ] ℂ)) ∞
      (fun y ↦ Bundle.TotalSpace.mk' ((Fin n → ℂ) [⋀^Fin (1 + 1)]→L[ℝ] ℂ) y
        (TauCeti.mextDeriv (θ k) y)) (W k) := by
    have hθ : ContMDiffOn 𝓘(ℝ, Fin n → ℂ)
        (𝓘(ℝ, Fin n → ℂ).prod 𝓘(ℝ, (Fin n → ℂ) [⋀^Fin 1]→L[ℝ] ℂ)) (∞ + 1)
        (fun y ↦ Bundle.TotalSpace.mk' ((Fin n → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) y (θ k y)) (W k) := by
      intro y hy
      exact (_hsmooth k y hy).contMDiffWithinAt
    have hsc : W k ⊆ closure (interior (W k)) := by
      rw [(_hW k).interior_eq]; exact subset_closure
    have h2 := TauCeti.contMDiffOn_mextDerivWithin (θ k) hθ (_hW k).uniqueMDiffOn hsc (n := ∞)
    refine h2.congr fun y hy ↦ ?_
    rw [TauCeti.mextDerivWithin_of_isOpen (_hW k) hy]
  have hg_smooth : ContMDiff 𝓘(ℝ, Fin n → ℂ)
      (𝓘(ℝ, Fin n → ℂ).prod 𝓘(ℝ, (Fin n → ℂ) [⋀^Fin (1 + 1)]→L[ℝ] ℂ)) ∞
      (fun y ↦ Bundle.TotalSpace.mk' ((Fin n → ℂ) [⋀^Fin (1 + 1)]→L[ℝ] ℂ) y (g y)) := by
    intro y0
    have h4 := (hlocal (j y0) y0 (hj y0)).contMDiffAt ((_hW (j y0)).mem_nhds (hj y0))
    refine h4.congr_of_eventuallyEq ?_
    filter_upwards [(_hW (j y0)).mem_nhds (hj y0)] with y hy
    rw [hg (j y0) y hy]
  have hgsf : TauCeti.IsSmoothForm 𝓘(ℝ, Fin n → ℂ) ∞ g :=
    (TauCeti.isSmoothForm_def ∞ g).mpr hg_smooth
  let hgmem : g ∈ TauCeti.smoothBundleForms 𝓘(ℝ, Fin n → ℂ) ℂ (Bundle.Trivial Y ℂ) (1 + 1) :=
    hgsf.mem_smoothBundleForms
  let Ωform : TauCeti.SmoothForm 𝓘(ℝ, Fin n → ℂ) Y ℂ (1 + 1) := ⟨g, hgmem⟩
  have h0 : TauCeti.mextDeriv g = 0 := by
    funext y
    show TauCeti.mextDeriv g y = 0
    have hk : y ∈ W (j y) := hj y
    have e1 : TauCeti.mextDeriv g y = TauCeti.mextDeriv (TauCeti.mextDeriv (θ (j y))) y := by
      apply TauCeti.mextDeriv_congr_of_eventuallyEq
      filter_upwards [(_hW (j y)).mem_nhds hk] with z hz
      exact hg (j y) z hz
    rw [e1, ← TauCeti.mextDerivWithin_of_isOpen (_hW (j y)) hk]
    have hsc : W (j y) ⊆ closure (interior (W (j y))) := by
      rw [(_hW (j y)).interior_eq]; exact subset_closure
    have hθ2 : ContMDiffOn 𝓘(ℝ, Fin n → ℂ)
        (𝓘(ℝ, Fin n → ℂ).prod 𝓘(ℝ, (Fin n → ℂ) [⋀^Fin 1]→L[ℝ] ℂ)) 2
        (fun z ↦ Bundle.TotalSpace.mk' ((Fin n → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) z (θ (j y) z)) (W (j y)) := by
      intro z hz
      exact ((_hsmooth (j y) z hz).of_le (by norm_num)).contMDiffWithinAt
    have hc := TauCeti.mextDerivWithin_mextDerivWithin (θ (j y)) hθ2 (_hW (j y)).uniqueMDiffOn hsc hk
    have heq : ∀ᶠ z in nhdsWithin y (W (j y)),
        TauCeti.mextDerivWithin (θ (j y)) (W (j y)) z = TauCeti.mextDeriv (θ (j y)) z := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact TauCeti.mextDerivWithin_of_isOpen (_hW (j y)) hz
    rw [← TauCeti.mextDerivWithin_congr_of_eventuallyEq heq
      (TauCeti.mextDerivWithin_of_isOpen (_hW (j y)) hk)]
    exact hc
  have hclosed : Ωform ∈ TauCeti.complexClosedForms 𝓘(ℝ, Fin n → ℂ) Y (1 + 1) := by
    rw [TauCeti.mem_complexClosedForms]
    apply Subtype.ext
    rw [TauCeti.mextDerivₗ_apply]
    funext y
    show TauCeti.mextDeriv g y = 0
    rw [h0]
    rfl
  let Ω : TauCeti.complexClosedForms 𝓘(ℝ, Fin n → ℂ) Y (1 + 1) := ⟨Ωform, hclosed⟩
  have hgtype : Ωform.IsOfType
      (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) Y) 1 1 := by
    rw [TauCeti.SmoothForm.isOfType_iff_forall]
    refine ⟨by norm_num, fun y ↦ ?_⟩
    have h1 : Ωform.val y = TauCeti.mextDeriv (θ (j y)) y := hg (j y) y (hj y)
    rw [h1]
    exact _htype (j y) y (hj y)
  obtain ⟨_, hA⟩ := (HodgeAtoms.smoothKForms (E := Fin n → ℂ) Y).2.2.2.2.1
  have hx₀ : g ∈ (HodgeAtoms.smoothKForms (E := Fin n → ℂ) Y).1 (1 + 1) :=
    (congrArg (fun A : ∀ k : ℕ, Submodule ℂ
      (∀ y : Y, TangentSpace 𝓘(ℝ, Fin n → ℂ) y [⋀^Fin k]→L[ℝ] ℂ) => g ∈ A (1 + 1)) hA).symm ▸
      (HodgeAtoms.mem_complexValuedForms_iff_isSmoothForm 𝓘(ℝ, Fin n → ℂ) Y (1 + 1) g).mpr hgsf
  let x : (HodgeAtoms.smoothKForms (E := Fin n → ℂ) Y).1 (1 + 1) := ⟨g, hx₀⟩
  let e := HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := Fin n → ℂ) Y (1 + 1)
  have hx : e x ∈
      (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) Y).typeForms 1 1 := by
    rw [TauCeti.SmoothAlmostComplexStructure.mem_typeForms]
    have hex : e x = Ωform := Subtype.ext rfl
    rw [hex]
    exact hgtype
  have hmem : (⟨x, hx⟩ : _) ∈ closedFormsOfTypePQ (E := Fin n → ℂ) Y 1 1 := by
    have hex : e x = Ωform := Subtype.ext rfl
    have h : e x ∈ TauCeti.complexClosedForms 𝓘(ℝ, Fin n → ℂ) Y (1 + 1) := by
      rw [hex]
      exact hclosed
    have h2 : TauCeti.complexMextDerivₗ 𝓘(ℝ, Fin n → ℂ) (1 + 1) (e x) = 0 := by
      rw [TauCeti.complexMextDerivₗ_apply]
      exact (TauCeti.mem_complexClosedForms _ _).mp h
    exact h2
  let η : closedFormsOfTypePQ (E := Fin n → ℂ) Y 1 1 := ⟨⟨x, hx⟩, hmem⟩
  refine ⟨Ω, η, ?_, ?_⟩
  · exact Subtype.ext rfl
  · intro j' y hy
    exact (hg j' y hy).symm

end HodgeAtoms
