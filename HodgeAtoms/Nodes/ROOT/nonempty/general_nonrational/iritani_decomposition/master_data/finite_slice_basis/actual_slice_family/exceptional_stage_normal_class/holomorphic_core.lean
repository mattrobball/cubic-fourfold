module

public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Oka.Analytic.RiemannExtension

/-!
# Line bundles which are holomorphic because of a section

A topological complex line bundle over a complex manifold, given by local frames, has holomorphic
transition functions as soon as it has a section whose coordinates in the frames are holomorphic
and vanish to first order at most.
-/

public section

open Bundle Set Filter Topology
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- A continuous quotient of two holomorphic functions is holomorphic if the denominator has nonzero
derivative at each of its zeros. -/
private theorem differentiableOn_of_mul_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {U : Set E} (hU : IsOpen U) {f g m : E → ℂ}
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U) (hm : ContinuousOn m U)
    (h : ∀ x ∈ U, m x * f x = g x) (h0 : ∀ x ∈ U, f x = 0 → fderiv ℂ f x ≠ 0) :
    DifferentiableOn ℂ m U := by
  refine DifferentiableOn.of_continuousOn_of_differentiableOn_diff_zero hU hf ?_ hm ?_
  · refine eq_empty_iff_forall_notMem.2 fun x hx ↦ ?_
    have hx' := interior_subset hx
    refine h0 x hx'.1 hx'.2 ?_
    have he : f =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [isOpen_interior.mem_nhds hx] with y hy using (interior_subset hy).2
    rw [he.fderiv_eq]
    exact fderiv_const_apply _
  · have hq : DifferentiableOn ℂ (fun x ↦ g x * (f x)⁻¹) (U \ f ⁻¹' {0}) :=
      (hg.mono sdiff_subset).mul
        (differentiableOn_inv.comp (hf.mono sdiff_subset) fun x hx ↦ hx.2)
    exact hq.congr fun x hx ↦ (eq_mul_inv_iff_mul_eq₀ hx.2).2 (h x hx.1)

/-- The manifold form of `differentiableOn_of_mul_eq`. -/
private theorem contMDiffOn_of_mul_eq {d : ℕ} {B : Type*} [TopologicalSpace B]
    [ChartedSpace (Fin d → ℂ) B] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω B] {W : Set B} (hW : IsOpen W)
    {f g m : B → ℂ} (hf : ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω f W)
    (hg : ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω g W) (hm : ContinuousOn m W)
    (h : ∀ x ∈ W, m x * f x = g x)
    (h0 : ∀ x ∈ W, f x = 0 → mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) f x ≠ 0) :
    ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω m W := by
  intro x hx
  let φ := extChartAt 𝓘(ℂ, Fin d → ℂ) x
  let U : Set (Fin d → ℂ) := φ.target ∩ φ.symm ⁻¹' W
  have hU : IsOpen U := (continuousOn_extChartAt_symm x).isOpen_inter_preimage
    (isOpen_extChartAt_target x) hW
  have hmaps : MapsTo φ.symm U W := fun y hy ↦ hy.2
  have hsymm : ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ω φ.symm U :=
    (contMDiffOn_extChartAt_symm x).mono inter_subset_left
  have hd {k : B → ℂ} (hk : ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω k W) :
      DifferentiableOn ℂ (k ∘ φ.symm) U :=
    (contMDiffOn_iff_contDiffOn.1 (hk.comp hsymm hmaps)).differentiableOn (by simp)
  have hxU : φ x ∈ U := ⟨mem_extChartAt_target x, by
    show φ.symm (φ x) ∈ W
    rw [extChartAt_to_inv]
    exact hx⟩
  have key : DifferentiableOn ℂ (m ∘ φ.symm) U := by
    refine differentiableOn_of_mul_eq hU (hd hf) (hd hg)
      (hm.comp hsymm.continuousOn hmaps) (fun y hy ↦ h _ hy.2) fun y hy hy0 hdy ↦ ?_
    have hys : φ.symm y ∈ φ.source := φ.map_target hy.1
    have hφ : MDifferentiableAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) φ (φ.symm y) :=
      mdifferentiableAt_extChartAt (by rwa [extChartAt_source] at hys)
    have hy' : φ (φ.symm y) = y := φ.right_inv hy.1
    have hfy : MDifferentiableAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) (f ∘ φ.symm) (φ (φ.symm y)) := by
      rw [hy']
      exact ((hd hf).differentiableAt (hU.mem_nhds hy)).mdifferentiableAt
    refine h0 _ hy.2 hy0 ?_
    have he : f =ᶠ[𝓝 (φ.symm y)] (f ∘ φ.symm) ∘ φ := by
      filter_upwards [(isOpen_extChartAt_source x).mem_nhds hys] with z hz
      exact congrArg f (φ.left_inv hz).symm
    rw [he.mfderiv_eq, mfderiv_comp _ hfy hφ, hy', mfderiv_eq_fderiv, hdy]
    ext v
    rfl
  have hmx : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω m x := by
    refine contMDiffAt_iff.2 ⟨hm.continuousAt (hW.mem_nhds hx), ?_⟩
    have h2 : ContDiffOn ℂ ω (m ∘ φ.symm) U := key.contDiffOn_of_finiteDimensional hU
    have h3 : ContDiffAt ℂ ω (m ∘ φ.symm) (φ x) := h2.contDiffAt (hU.mem_nhds hxU)
    exact h3.contDiffWithinAt
  exact hmx.contMDiffWithinAt

variable {d : ℕ} {B ι : Type*} [TopologicalSpace B] [ChartedSpace (Fin d → ℂ) B]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ω B] (Z : VectorBundleCore ℂ B ℂ ι) (σ : ι → B → ℂ)

/-- **Holomorphic transition functions from a section.** Let `Z` be a system of continuous transition
functions of a complex line bundle over a complex manifold, and let `σ a` be the coordinates of a
section in its frames. If each `σ a` is holomorphic with nonzero derivative at each zero, then the
transition functions are holomorphic. -/
theorem isContMDiff_of_section_coordinates
    (hσ : ∀ a, ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω (σ a) (Z.baseSet a))
    (hcomp : ∀ a b, ∀ x ∈ Z.baseSet a ∩ Z.baseSet b, Z.coordChange a b x (σ a x) = σ b x)
    (hreg : ∀ a, ∀ x ∈ Z.baseSet a, σ a x = 0 → mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) (σ a) x ≠ 0) :
    Z.IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω := by
  refine ⟨fun a b ↦ ?_⟩
  have hlin (x : B) : Z.coordChange a b x =
      Z.coordChange a b x 1 • ContinuousLinearMap.id ℂ ℂ := by
    ext
    simp
  have h1 : ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω (fun x ↦ Z.coordChange a b x 1)
      (Z.baseSet a ∩ Z.baseSet b) := by
    refine contMDiffOn_of_mul_eq ((Z.isOpen_baseSet a).inter (Z.isOpen_baseSet b))
      ((hσ a).mono inter_subset_left) ((hσ b).mono inter_subset_right)
      ((Z.continuousOn_coordChange a b).clm_apply continuousOn_const) (fun x hx ↦ ?_)
      fun x hx ↦ hreg a x hx.1
    rw [← hcomp a b x hx]
    conv_rhs => rw [hlin x]
    simp
  exact (h1.smul contMDiffOn_const).congr fun x _ ↦ hlin x

/-- The section with coordinates `σ a` in the frames of `Z`. -/
private theorem localTriv_section
    (hcomp : ∀ a b, ∀ x ∈ Z.baseSet a ∩ Z.baseSet b, Z.coordChange a b x (σ a x) = σ b x)
    (a : ι) (x : B) (hx : x ∈ Z.baseSet a) :
    (Z.localTriv a (⟨x, σ (Z.indexAt x) x⟩ : TotalSpace ℂ Z.Fiber)).2 = σ a x :=
  hcomp _ _ x ⟨Z.mem_baseSet_at x, hx⟩

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω B] in
/-- **The section of a line bundle with given holomorphic coordinates.** In the situation of
`isContMDiff_of_section_coordinates`, the coordinates `σ a` come from a holomorphic section of the
holomorphic line bundle, with nonzero derivative at each zero in the preferred trivialization. -/
theorem exists_section_of_coordinates
    (hσ : ∀ a, ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω (σ a) (Z.baseSet a))
    (hcomp : ∀ a b, ∀ x ∈ Z.baseSet a ∩ Z.baseSet b, Z.coordChange a b x (σ a x) = σ b x)
    (hreg : ∀ a, ∀ x ∈ Z.baseSet a, σ a x = 0 → mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) (σ a) x ≠ 0) :
    ∃ s : ∀ x, Z.Fiber x,
      ContMDiff 𝓘(ℂ, Fin d → ℂ) (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) ω
        (fun x ↦ TotalSpace.mk' ℂ x (s x)) ∧
      (∀ a, ∀ x ∈ Z.baseSet a, (s x = 0 ↔ σ a x = 0)) ∧
      ∀ x, s x = 0 → mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ)
        (fun y ↦ (trivializationAt ℂ Z.Fiber x ⟨y, s y⟩).2) x ≠ 0 := by
  let s : ∀ x, Z.Fiber x := fun x ↦ σ (Z.indexAt x) x
  have hev (x : B) : (fun y ↦ (trivializationAt ℂ Z.Fiber x
      (⟨y, s y⟩ : TotalSpace ℂ Z.Fiber)).2) =ᶠ[𝓝 x] σ (Z.indexAt x) := by
    filter_upwards [(Z.isOpen_baseSet _).mem_nhds (Z.mem_baseSet_at x)] with y hy
    exact localTriv_section Z σ hcomp (Z.indexAt x) y hy
  refine ⟨s, fun x ↦ ?_, fun a x hx ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩,
    fun x h0 h ↦ ?_⟩
  · refine (Bundle.contMDiffAt_section_iff (s := fun y ↦ s y) x).2 ?_
    exact ((hσ _).contMDiffAt ((Z.isOpen_baseSet _).mem_nhds
      (Z.mem_baseSet_at x))).congr_of_eventuallyEq (hev x)
  · exact (hcomp _ a x ⟨Z.mem_baseSet_at x, hx⟩).symm.trans
      ((congrArg (Z.coordChange (Z.indexAt x) a x) h).trans (map_zero _))
  · exact (hcomp a _ x ⟨hx, Z.mem_baseSet_at x⟩).symm.trans
      ((congrArg (Z.coordChange a (Z.indexAt x) x) h).trans (map_zero _))
  · exact hreg _ x (Z.mem_baseSet_at x) h0 ((hev x).mfderiv_eq.symm.trans h)

end HodgeAtoms
