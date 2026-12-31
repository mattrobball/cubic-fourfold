module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Topology.VectorBundle.Basic
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

public section

open Bundle Topology Filter Asymptotics
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Product rule at a zero of the second factor: the first factor need only be continuous. -/
theorem hasFDerivAt_mul_of_apply_eq_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (g s : E → ℂ) (a : E) (s' : E →L[ℂ] ℂ) (hg : ContinuousAt g a) (hs : HasFDerivAt s s' a)
    (h0 : s a = 0) : HasFDerivAt (fun y => g y * s y) (g a • s') a := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hg' : Tendsto (fun h : E => g (a + h)) (𝓝 0) (𝓝 (g a)) := by
    have hadd : Tendsto (fun h : E => a + h) (𝓝 0) (𝓝 a) := by
      have h := (tendsto_const_nhds (x := a) (f := 𝓝 (0 : E))).add
        (tendsto_id : Tendsto (fun h : E => h) (𝓝 0) (𝓝 0))
      simpa only [add_zero, id_eq] using h
    exact hg.tendsto.comp hadd
  have h1 : (fun h : E => g (a + h) * (s (a + h) - s a - s' h)) =o[𝓝 0] fun h => h := by
    have hbig : (fun h : E => g (a + h)) =O[𝓝 0] fun _ => (1 : ℝ) := hg'.isBigO_one ℝ
    have := hbig.mul_isLittleO
      (hasFDerivAt_iff_isLittleO_nhds_zero.mp hs).norm_right
    exact IsLittleO.of_norm_right (by simpa only [one_mul] using this)
  have h2 : (fun h : E => (g (a + h) - g a) * s' h) =o[𝓝 0] fun h => h := by
    have hsmall : (fun h : E => g (a + h) - g a) =o[𝓝 0] fun _ => (1 : ℝ) := by
      rw [isLittleO_one_iff]
      simpa using hg'.sub_const (g a)
    have := hsmall.mul_isBigO (s'.isBigO_id (𝓝 0)).norm_right
    exact IsLittleO.of_norm_right (by simpa only [one_mul] using this)
  refine (h1.add h2).congr_left fun h => ?_
  simp only [smul_apply, smul_eq_mul, h0]
  ring

/-- Manifold version of the product rule at a zero of the second factor. -/
theorem hasMFDerivAt_mul_of_apply_eq_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : Type} [TopologicalSpace M] [ChartedSpace E M]
    (g s : M → ℂ) (p : M) (hg : ContinuousAt g p)
    (hs : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ) s p) (h0 : s p = 0) :
    HasMFDerivAt 𝓘(ℂ, E) 𝓘(ℂ) (fun y => g y * s y) p
      (g p • (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) s p : E →L[ℂ] ℂ)) := by
  refine ⟨hg.mul hs.continuousAt, ?_⟩
  have hsd := hs.hasMFDerivAt.2
  simp only [modelWithCornersSelf_coe, Set.range_id, hasFDerivWithinAt_univ] at hsd ⊢
  have hleft : (extChartAt 𝓘(ℂ, E) p).symm (extChartAt 𝓘(ℂ, E) p p) = p :=
    extChartAt_to_inv p
  have hgc : ContinuousAt (g ∘ (extChartAt 𝓘(ℂ, E) p).symm) (extChartAt 𝓘(ℂ, E) p p) := by
    refine ContinuousAt.comp ?_ (continuousAt_extChartAt_symm p)
    rwa [hleft]
  have hzero : writtenInExtChartAt 𝓘(ℂ, E) 𝓘(ℂ) p s (extChartAt 𝓘(ℂ, E) p p) = 0 := by
    show s ((extChartAt 𝓘(ℂ, E) p).symm (extChartAt 𝓘(ℂ, E) p p)) = 0
    rw [hleft, h0]
  have h := hasFDerivAt_mul_of_apply_eq_zero (g ∘ (extChartAt 𝓘(ℂ, E) p).symm)
    (writtenInExtChartAt 𝓘(ℂ, E) 𝓘(ℂ) p s) (extChartAt 𝓘(ℂ, E) p p) _ hgc hsd hzero
  have hval : (g ∘ (extChartAt 𝓘(ℂ, E) p).symm) (extChartAt 𝓘(ℂ, E) p p) = g p :=
    congrArg g hleft
  rw [hval] at h
  exact h

/-- **The normal weight at a transverse zero.** Let `j : X → Y` be a holomorphic immersion of
codimension one into the fixed locus of a `ℂˣ`-action, `σ` an invariant section of an equivariant
line bundle vanishing on `j X` with nonzero derivative there, and `w` a holomorphic function near
`j X` of weight `-1` vanishing on `j X` with nonzero derivative there. Then `dσ / dw` is a
continuous nowhere-zero section of `j^* L` on which `t` acts by `t⁻¹`. -/
theorem exists_weight_neg_one_section_of_transverse_zero {n : ℕ} {X Y : Type}
    [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [TopologicalSpace Y] [ChartedSpace (Fin (n + 1) → ℂ) Y]
    [IsManifold 𝓘(ℂ, Fin (n + 1) → ℂ) ω Y] [MulAction ℂˣ Y]
    (j : X → Y) (hj : ∀ x, MDifferentiableAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) j x)
    (hjinj : ∀ x, Function.Injective
      (mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) j x))
    (L : Y → Type) [∀ y, AddCommGroup (L y)] [∀ y, Module ℂ (L y)]
    [∀ y, TopologicalSpace (L y)] [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L]
    [VectorBundle ℂ ℂ L]
    (σ : ∀ y, L y)
    (hσ : ∀ y₀, ContMDiffOn 𝓘(ℂ, Fin (n + 1) → ℂ) 𝓘(ℂ) ω
      (fun z => (trivializationAt ℂ L y₀ ⟨z, σ z⟩).2) (trivializationAt ℂ L y₀).baseSet)
    (hσd : ∀ x, mfderiv 𝓘(ℂ, Fin (n + 1) → ℂ) 𝓘(ℂ)
      (fun z => (trivializationAt ℂ L (j x) ⟨z, σ z⟩).2) (j x) ≠ 0)
    (hσ0 : ∀ x, σ (j x) = 0)
    (w : Y → ℂ) (U : Set Y) (hU : IsOpen U) (hjU : ∀ x, j x ∈ U)
    (hw : ContMDiffOn 𝓘(ℂ, Fin (n + 1) → ℂ) 𝓘(ℂ) ω w U)
    (hw0 : ∀ x, w (j x) = 0)
    (hwd : ∀ x, mfderiv 𝓘(ℂ, Fin (n + 1) → ℂ) 𝓘(ℂ) w (j x) ≠ 0)
    (ρ : ∀ (t : ℂˣ) (y : Y), L y →L[ℂ] L (t • y))
    (hc : Continuous (fun p : ℂˣ × TotalSpace ℂ L =>
      (⟨p.1 • p.2.1, ρ p.1 p.2.1 p.2.2⟩ : TotalSpace ℂ L)))
    (hfix : ∀ (t : ℂˣ) x, t • j x = j x)
    (hm : ∀ (t : ℂˣ) x, MDifferentiableAt 𝓘(ℂ, Fin (n + 1) → ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ)
      (fun y : Y => t • y) (j x))
    (hwt : ∀ (t : ℂˣ) y, y ∈ U → w (t • y) = ((t : ℂ)⁻¹) * w y)
    (hinv : ∀ (t : ℂˣ) y, ρ t y (σ y) = σ (t • y))
    (hjc : Continuous j) :
    ∃ τ : ∀ x, L (j x),
      Continuous (fun x => (⟨j x, τ x⟩ : TotalSpace ℂ L)) ∧ (∀ x, τ x ≠ 0) ∧
      ∀ (t : ℂˣ) x, (⟨t • j x, ρ t (j x) (τ x)⟩ : TotalSpace ℂ L) =
        ⟨j x, ((t : ℂ)⁻¹) • τ x⟩ := by
  -- coordinates of `σ` in a frame, and transition functions between frames
  let s : Y → Y → ℂ := fun y₀ z => (trivializationAt ℂ L y₀ ⟨z, σ z⟩).2
  have hzero : ∀ (y₀ : Y) (x : X), j x ∈ (trivializationAt ℂ L y₀).baseSet → s y₀ (j x) = 0 := by
    intro y₀ x hx
    have h := ((trivializationAt ℂ L y₀).linear ℂ hx).map_zero
    show (trivializationAt ℂ L y₀ ⟨j x, σ (j x)⟩).2 = 0
    rw [hσ0]
    exact h
  have hmem : ∀ y : Y, y ∈ (trivializationAt ℂ L y).baseSet := fun y =>
    FiberBundle.mem_baseSet_trivializationAt' y
  have hbs : ∀ (y₀ y : Y), y ∈ (trivializationAt ℂ L y₀).baseSet →
      (trivializationAt ℂ L y₀).baseSet ∈ 𝓝 y := fun y₀ y hy =>
    (trivializationAt ℂ L y₀).open_baseSet.mem_nhds hy
  have hsd : ∀ (y₀ y : Y), y ∈ (trivializationAt ℂ L y₀).baseSet →
      MDifferentiableAt 𝓘(ℂ, Fin (n + 1) → ℂ) 𝓘(ℂ) (s y₀) y := fun y₀ y hy =>
    ((hσ y₀).contMDiffAt (hbs y₀ y hy)).mdifferentiableAt (by simp)
  have hwdiff : ∀ y ∈ U, MDifferentiableAt 𝓘(ℂ, Fin (n + 1) → ℂ) 𝓘(ℂ) w y := fun y hy =>
    (hw.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  let A : X → ((Fin (n + 1) → ℂ) →L[ℂ] ℂ) := fun x =>
    mfderiv 𝓘(ℂ, Fin (n + 1) → ℂ) 𝓘(ℂ) (s (j x)) (j x)
  let B : X → ((Fin (n + 1) → ℂ) →L[ℂ] ℂ) := fun x =>
    mfderiv 𝓘(ℂ, Fin (n + 1) → ℂ) 𝓘(ℂ) w (j x)
  -- a function vanishing along `j` has derivative killing the image of `dj`
  have hkill : ∀ (F : Y → ℂ) (x : X),
      MDifferentiableAt 𝓘(ℂ, Fin (n + 1) → ℂ) 𝓘(ℂ) F (j x) →
      (∀ᶠ x' in 𝓝 x, F (j x') = 0) →
      ∀ u : Fin n → ℂ, (mfderiv 𝓘(ℂ, Fin (n + 1) → ℂ) 𝓘(ℂ) F (j x) : (Fin (n + 1) → ℂ) →L[ℂ] ℂ)
        ((mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) j x :
          (Fin n → ℂ) →L[ℂ] (Fin (n + 1) → ℂ)) u) = 0 := by
    intro F x hF h0 u
    have hcomp := mfderiv_comp x hF (hj x)
    have heq : (F ∘ j) =ᶠ[𝓝 x] fun _ => (0 : ℂ) := h0
    have hz : mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) (F ∘ j) x = 0 :=
      heq.mfderiv_eq.trans (hasMFDerivAt_const (I := 𝓘(ℂ, Fin n → ℂ)) (I' := 𝓘(ℂ))
        (0 : ℂ) x).mfderiv
    rw [hz] at hcomp
    exact (congrArg (fun φ : (Fin n → ℂ) →L[ℂ] ℂ => φ u) hcomp).symm
  have hratio : ∀ x, ∃ c : ℂ, c ≠ 0 ∧ A x = c • B x := by
    intro x
    let D : (Fin n → ℂ) →L[ℂ] (Fin (n + 1) → ℂ) :=
      mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) j x
    have hA0 : ∀ u, A x (D u) = 0 := by
      refine hkill (s (j x)) x (hsd _ _ (hmem _)) ?_
      filter_upwards [hjc.continuousAt.preimage_mem_nhds (hbs _ _ (hmem (j x)))] with x' hx'
      exact hzero _ _ hx'
    have hB0 : ∀ u, B x (D u) = 0 :=
      hkill w x (hwdiff _ (hjU x)) (Eventually.of_forall hw0)
    have hBne : B x ≠ 0 := hwd x
    obtain ⟨v, hv⟩ : ∃ v, B x v = 1 := by
      obtain ⟨v, hv⟩ : ∃ v, B x v ≠ 0 := by
        by_contra h
        push Not at h
        exact hBne (ContinuousLinearMap.ext h)
      exact ⟨(B x v)⁻¹ • v, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv]⟩
    have hker : LinearMap.range D.toLinearMap = LinearMap.ker (B x).toLinearMap := by
      refine Submodule.eq_of_le_of_finrank_le ?_ ?_
      · rintro _ ⟨u, rfl⟩
        exact hB0 u
      · have hr : Module.finrank ℂ (LinearMap.range D.toLinearMap) = n := by
          rw [LinearMap.finrank_range_of_inj (f := D.toLinearMap) (hjinj x),
            Module.finrank_fin_fun]
        have hsum := LinearMap.finrank_range_add_finrank_ker (B x).toLinearMap
        have hrange : LinearMap.range (B x).toLinearMap = ⊤ := by
          refine LinearMap.range_eq_top.mpr fun c => ⟨c • v, ?_⟩
          simp [hv]
        rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hsum
        omega
    have hprop : A x = A x v • B x := by
      apply ContinuousLinearMap.ext
      intro u
      have hu : u - (B x u) • v ∈ LinearMap.ker (B x).toLinearMap := by
        show B x (u - (B x u) • v) = 0
        rw [map_sub, map_smul, hv, smul_eq_mul, mul_one, sub_self]
      rw [← hker] at hu
      obtain ⟨u', hu'⟩ := hu
      have h := hA0 u'
      rw [show D u' = u - (B x u) • v from hu', map_sub, map_smul, sub_eq_zero] at h
      rw [h, smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
    refine ⟨A x v, fun h0 => hσd x ?_, hprop⟩
    show A x = 0
    refine hprop.trans ?_
    rw [h0]
    exact zero_smul ℂ (B x)
  choose c hc0 hcAB using hratio
  let τ : ∀ x, L (j x) := fun x => (trivializationAt ℂ L (j x)).symm (j x) (c x)
  have hτcoord : ∀ x, (trivializationAt ℂ L (j x) ⟨j x, τ x⟩).2 = c x := fun x =>
    congrArg Prod.snd ((trivializationAt ℂ L (j x)).apply_mk_symm (hmem _) (c x))
  -- change of frame
  have hframe : ∀ (y₀ y₁ y : Y), y ∈ (trivializationAt ℂ L y₀).baseSet →
      y ∈ (trivializationAt ℂ L y₁).baseSet → ∀ v : L y,
      (trivializationAt ℂ L y₁ ⟨y, v⟩).2 =
        (trivializationAt ℂ L y₁ ⟨y, (trivializationAt ℂ L y₀).symm y 1⟩).2 *
          (trivializationAt ℂ L y₀ ⟨y, v⟩).2 := by
    intro y₀ y₁ y h₀ h₁ v
    have hv : v = (trivializationAt ℂ L y₀ ⟨y, v⟩).2 •
        (trivializationAt ℂ L y₀).symm y 1 := by
      have h1 : (trivializationAt ℂ L y₀).symm y ((trivializationAt ℂ L y₀ ⟨y, v⟩).2 • (1 : ℂ)) =
          (trivializationAt ℂ L y₀ ⟨y, v⟩).2 • (trivializationAt ℂ L y₀).symm y 1 := by
        have h := ((trivializationAt ℂ L y₀).continuousLinearEquivAt ℂ y h₀).symm.map_smul
          ((trivializationAt ℂ L y₀ ⟨y, v⟩).2) (1 : ℂ)
        rw [Trivialization.symm_continuousLinearEquivAt_eq] at h
        rw [Trivialization.symmL_apply (R := ℂ) _ h₀,
          Trivialization.symmL_apply (R := ℂ) _ h₀] at h
        exact h
      rw [smul_eq_mul, mul_one] at h1
      rw [← h1]
      exact ((trivializationAt ℂ L y₀).symm_apply_apply_mk h₀ v).symm
    conv_lhs => rw [hv]
    have h2 := ((trivializationAt ℂ L y₁).linear ℂ h₁).map_smul
      ((trivializationAt ℂ L y₀ ⟨y, v⟩).2) ((trivializationAt ℂ L y₀).symm y 1)
    rw [h2, smul_eq_mul, mul_comm]
  have htrans : ∀ (y₀ y₁ : Y) (x : X), j x ∈ (trivializationAt ℂ L y₀).baseSet →
      j x ∈ (trivializationAt ℂ L y₁).baseSet →
      (mfderiv 𝓘(ℂ, Fin (n + 1) → ℂ) 𝓘(ℂ) (s y₁) (j x) : (Fin (n + 1) → ℂ) →L[ℂ] ℂ) =
        (trivializationAt ℂ L y₁ ⟨j x, (trivializationAt ℂ L y₀).symm (j x) 1⟩).2 •
          (mfderiv 𝓘(ℂ, Fin (n + 1) → ℂ) 𝓘(ℂ) (s y₀) (j x) :
            (Fin (n + 1) → ℂ) →L[ℂ] ℂ) := by
    intro y₀ y₁ x h₀ h₁
    let g : Y → ℂ := fun y =>
      (trivializationAt ℂ L y₁ ⟨y, (trivializationAt ℂ L y₀).symm y 1⟩).2
    have hgc : ContinuousAt g (j x) := by
      have hsymm : ContinuousAt (fun y => (⟨y, (trivializationAt ℂ L y₀).symm y 1⟩ :
          TotalSpace ℂ L)) (j x) := by
        have h := (trivializationAt ℂ L y₀).continuousOn_symm
        have hpair : ContinuousOn (fun y : Y => (y, (1 : ℂ)))
            (trivializationAt ℂ L y₀).baseSet :=
          (continuous_id.prodMk continuous_const).continuousOn
        have hco := h.comp hpair (fun y hy => ⟨hy, Set.mem_univ _⟩)
        exact hco.continuousAt (hbs _ _ h₀)
      have hT := (trivializationAt ℂ L y₁).continuousOn.continuousAt
        ((trivializationAt ℂ L y₁).open_source.mem_nhds
          ((trivializationAt ℂ L y₁).mem_source.mpr
            (show (⟨j x, (trivializationAt ℂ L y₀).symm (j x) 1⟩ : TotalSpace ℂ L).proj ∈ _
              from h₁)))
      exact continuous_snd.continuousAt.comp (hT.comp (f := fun y =>
        (⟨y, (trivializationAt ℂ L y₀).symm y 1⟩ : TotalSpace ℂ L)) (x := j x) hsymm)
    have heq : s y₁ =ᶠ[𝓝 (j x)] fun y => g y * s y₀ y := by
      filter_upwards [hbs _ _ h₀, hbs _ _ h₁] with y hy₀ hy₁
      exact hframe y₀ y₁ y hy₀ hy₁ (σ y)
    have h := hasMFDerivAt_mul_of_apply_eq_zero g (s y₀) (j x) hgc (hsd _ _ h₀) (hzero _ _ h₀)
    exact heq.mfderiv_eq.trans h.mfderiv
  have hcoordτ : ∀ (y₀ : Y) (x : X), j x ∈ (trivializationAt ℂ L y₀).baseSet →
      (mfderiv 𝓘(ℂ, Fin (n + 1) → ℂ) 𝓘(ℂ) (s y₀) (j x) : (Fin (n + 1) → ℂ) →L[ℂ] ℂ) =
        (trivializationAt ℂ L y₀ ⟨j x, τ x⟩).2 • B x := by
    intro y₀ x hx
    rw [htrans (j x) y₀ x (hmem _) hx, hframe (j x) y₀ (j x) (hmem _) hx (τ x), hτcoord,
      mul_smul]
    exact congrArg _ (hcAB x)
  refine ⟨τ, ?_, ?_, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro x₀
    rw [FiberBundle.continuousAt_totalSpace]
    refine ⟨hjc.continuousAt, ?_⟩
    let y₀ := j x₀
    let φ := extChartAt 𝓘(ℂ, Fin (n + 1) → ℂ) y₀
    let V : Set Y := (trivializationAt ℂ L y₀).baseSet ∩ U
    have hV : IsOpen V := (trivializationAt ℂ L y₀).open_baseSet.inter hU
    let O : Set (Fin (n + 1) → ℂ) := φ.target ∩ φ.symm ⁻¹' V
    have hO : IsOpen O :=
      (continuousOn_extChartAt_symm y₀).isOpen_inter_preimage (isOpen_extChartAt_target y₀) hV
    let F : (Fin (n + 1) → ℂ) → ℂ := fun a => s y₀ (φ.symm a)
    let G : (Fin (n + 1) → ℂ) → ℂ := fun a => w (φ.symm a)
    have hsymm : ContMDiffOn 𝓘(ℂ, Fin (n + 1) → ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) ω φ.symm O :=
      (contMDiffOn_extChartAt_symm y₀).mono Set.inter_subset_left
    have hF : ContDiffOn ℂ ω F O :=
      contMDiffOn_iff_contDiffOn.mp ((hσ y₀).comp hsymm (fun a ha => ha.2.1))
    have hG : ContDiffOn ℂ ω G O :=
      contMDiffOn_iff_contDiffOn.mp (hw.comp hsymm (fun a ha => ha.2.2))
    have hFc : ContinuousOn (fderiv ℂ F) O := hF.continuousOn_fderiv_of_isOpen hO (by simp)
    have hGc : ContinuousOn (fderiv ℂ G) O := hG.continuousOn_fderiv_of_isOpen hO (by simp)
    -- points of `X` near `x₀`
    have hnear : ∀ᶠ x in 𝓝 x₀, j x ∈ V ∧ j x ∈ φ.source := by
      have h1 : V ∩ φ.source ∈ 𝓝 (j x₀) :=
        inter_mem (hV.mem_nhds ⟨hmem _, hjU x₀⟩) (extChartAt_source_mem_nhds y₀)
      exact hjc.continuousAt.preimage_mem_nhds h1
    have hmemO : ∀ x, j x ∈ V → j x ∈ φ.source → φ (j x) ∈ O := by
      intro x h1 h2
      refine ⟨φ.map_source h2, ?_⟩
      show φ.symm (φ (j x)) ∈ V
      rw [φ.left_inv h2]
      exact h1
    have hfd : ∀ x, j x ∈ V → j x ∈ φ.source →
        fderiv ℂ F (φ (j x)) = (trivializationAt ℂ L y₀ ⟨j x, τ x⟩).2 • fderiv ℂ G (φ (j x)) ∧
        fderiv ℂ G (φ (j x)) ≠ 0 := by
      intro x h1 h2
      have hleft : φ.symm (φ (j x)) = j x := φ.left_inv h2
      have hsd' : MDifferentiableAt 𝓘(ℂ, Fin (n + 1) → ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) φ.symm
          (φ (j x)) :=
        ((hsymm.contMDiffAt (hO.mem_nhds (hmemO x h1 h2)))).mdifferentiableAt (by simp)
      have hchain : ∀ (f : Y → ℂ), MDifferentiableAt 𝓘(ℂ, Fin (n + 1) → ℂ) 𝓘(ℂ) f (j x) →
          fderiv ℂ (f ∘ φ.symm) (φ (j x)) =
            (mfderiv 𝓘(ℂ, Fin (n + 1) → ℂ) 𝓘(ℂ) f (j x) : (Fin (n + 1) → ℂ) →L[ℂ] ℂ).comp
              (mfderiv 𝓘(ℂ, Fin (n + 1) → ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) φ.symm (φ (j x)) :
                (Fin (n + 1) → ℂ) →L[ℂ] (Fin (n + 1) → ℂ)) := by
        intro f hf
        have h := mfderiv_comp_of_eq (x := φ (j x)) hf hsd' hleft
        have hd : DifferentiableAt ℂ (f ∘ φ.symm) (φ (j x)) :=
          mdifferentiableAt_iff_differentiableAt.mp (hf.comp_of_eq (φ (j x)) hsd' hleft)
        have key : ∀ q : Y, q = j x →
            (mfderiv 𝓘(ℂ, Fin (n + 1) → ℂ) 𝓘(ℂ) f q : (Fin (n + 1) → ℂ) →L[ℂ] ℂ) =
              mfderiv 𝓘(ℂ, Fin (n + 1) → ℂ) 𝓘(ℂ) f (j x) := by
          intro q hq
          subst hq
          rfl
        refine hd.hasFDerivAt.hasMFDerivAt.mfderiv.symm.trans (h.trans ?_)
        exact congrArg (fun D : (Fin (n + 1) → ℂ) →L[ℂ] ℂ => D.comp
          (mfderiv 𝓘(ℂ, Fin (n + 1) → ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) φ.symm (φ (j x)) :
            (Fin (n + 1) → ℂ) →L[ℂ] (Fin (n + 1) → ℂ))) (key _ hleft)
      have hφd : MDifferentiableAt 𝓘(ℂ, Fin (n + 1) → ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) φ (j x) :=
        mdifferentiableAt_extChartAt (by
          rw [← extChartAt_source 𝓘(ℂ, Fin (n + 1) → ℂ)]; exact h2)
      constructor
      · have hF' := hchain (s y₀) (hsd _ _ h1.1)
        have hG' := hchain w (hwdiff _ h1.2)
        change fderiv ℂ F (φ (j x)) = _ at hF'
        change fderiv ℂ G (φ (j x)) = _ at hG'
        rw [hF', hG', hcoordτ y₀ x h1.1]
        exact ContinuousLinearMap.ext fun _ => rfl
      · intro h0
        apply hwd x
        have heq : w =ᶠ[𝓝 (j x)] G ∘ φ := by
          filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℂ, Fin (n + 1) → ℂ)) y₀).mem_nhds h2]
            with y hy
          exact (congrArg w (φ.left_inv hy)).symm
        have hGd : MDifferentiableAt 𝓘(ℂ, Fin (n + 1) → ℂ) 𝓘(ℂ) G (φ (j x)) :=
          ((hG.contDiffAt (hO.mem_nhds (hmemO x h1 h2))).differentiableAt
            (by simp)).mdifferentiableAt
        have h := mfderiv_comp (x := j x) hGd hφd
        have hG' : mfderiv 𝓘(ℂ, Fin (n + 1) → ℂ) 𝓘(ℂ) G (φ (j x)) = fderiv ℂ G (φ (j x)) :=
          hGd.differentiableAt.hasFDerivAt.hasMFDerivAt.mfderiv
        refine heq.mfderiv_eq.trans (h.trans ?_)
        rw [hG', h0]
        exact ContinuousLinearMap.zero_comp _
    have hx₀V : j x₀ ∈ V := ⟨hmem _, hjU x₀⟩
    have hx₀s : j x₀ ∈ φ.source := mem_extChartAt_source y₀
    obtain ⟨v, hv⟩ : ∃ v, fderiv ℂ G (φ (j x₀)) v ≠ 0 := by
      by_contra h
      push Not at h
      exact (hfd x₀ hx₀V hx₀s).2 (ContinuousLinearMap.ext h)
    have hcomp : ContinuousAt (fun x => φ (j x)) x₀ :=
      (continuousAt_extChartAt y₀).comp hjc.continuousAt
    have hFv : ContinuousAt (fun x => fderiv ℂ F (φ (j x)) v) x₀ :=
      (((hFc.continuousAt (hO.mem_nhds (hmemO x₀ hx₀V hx₀s))).comp
        (f := fun x => φ (j x)) (x := x₀) hcomp).clm_apply continuousAt_const)
    have hGv : ContinuousAt (fun x => fderiv ℂ G (φ (j x)) v) x₀ :=
      (((hGc.continuousAt (hO.mem_nhds (hmemO x₀ hx₀V hx₀s))).comp
        (f := fun x => φ (j x)) (x := x₀) hcomp).clm_apply continuousAt_const)
    refine (hFv.div hGv hv).congr ?_
    filter_upwards [hnear, hGv.eventually_ne hv] with x hx hne
    rw [Pi.div_apply, (hfd x hx.1 hx.2).1, smul_apply, smul_eq_mul,
      mul_div_cancel_right₀ _ hne]
  · intro x h0
    apply hc0 x
    rw [← hτcoord x, h0]
    exact ((trivializationAt ℂ L (j x)).linear ℂ (hmem _)).map_zero
  · intro t x
    let p := j x
    let T := trivializationAt ℂ L p
    have htp : t • p = p := hfix t x
    have htcont : ContinuousAt (fun y : Y => t • y) p := (hm t x).continuousAt
    have htpmem : t • p ∈ T.baseSet := by rw [htp]; exact hmem _
    have hev : ∀ᶠ y in 𝓝 p, y ∈ T.baseSet ∧ t • y ∈ T.baseSet ∧ y ∈ U :=
      Filter.Eventually.and (hbs _ _ (hmem p)) (Filter.Eventually.and
        (htcont.preimage_mem_nhds (hbs _ _ htpmem)) (hU.mem_nhds (hjU x)))
    let a : Y → ℂ := fun y => (T ⟨t • y, ρ t y (T.symm y 1)⟩).2
    have hρa : ∀ y, y ∈ T.baseSet → t • y ∈ T.baseSet → ∀ v : L y,
        (T ⟨t • y, ρ t y v⟩).2 = a y * (T ⟨y, v⟩).2 := by
      intro y hy hty v
      have hv : v = (T ⟨y, v⟩).2 • T.symm y 1 := by
        have h1 : T.symm y ((T ⟨y, v⟩).2 • (1 : ℂ)) = (T ⟨y, v⟩).2 • T.symm y 1 := by
          have h := (T.continuousLinearEquivAt ℂ y hy).symm.map_smul ((T ⟨y, v⟩).2) (1 : ℂ)
          rw [Trivialization.symm_continuousLinearEquivAt_eq] at h
          rw [Trivialization.symmL_apply (R := ℂ) _ hy,
            Trivialization.symmL_apply (R := ℂ) _ hy] at h
          exact h
        rw [smul_eq_mul, mul_one] at h1
        rw [← h1]
        exact (T.symm_apply_apply_mk hy v).symm
      conv_lhs => rw [hv, map_smul]
      have h2 := (T.linear ℂ hty).map_smul ((T ⟨y, v⟩).2) (ρ t y (T.symm y 1))
      rw [h2, smul_eq_mul, mul_comm]
    have hac : ContinuousAt a p := by
      have hsymm : ContinuousAt (fun y => (⟨y, T.symm y 1⟩ : TotalSpace ℂ L)) p := by
        have hpair : ContinuousOn (fun y : Y => (y, (1 : ℂ))) T.baseSet :=
          (continuous_id.prodMk continuous_const).continuousOn
        have hco := T.continuousOn_symm.comp hpair (fun y hy => ⟨hy, Set.mem_univ _⟩)
        exact hco.continuousAt (hbs _ _ (hmem p))
      have hact : ContinuousAt (fun y => (⟨t • y, ρ t y (T.symm y 1)⟩ : TotalSpace ℂ L)) p :=
        (hc.continuousAt (x := (t, ⟨p, T.symm p 1⟩))).comp
          (f := fun y => (t, (⟨y, T.symm y 1⟩ : TotalSpace ℂ L))) (x := p)
          (continuousAt_const.prodMk hsymm)
      have hT := T.continuousOn.continuousAt (T.open_source.mem_nhds
        (T.mem_source.mpr (show (⟨t • p, ρ t p (T.symm p 1)⟩ : TotalSpace ℂ L).proj ∈ _
          from htpmem)))
      exact continuous_snd.continuousAt.comp (hT.comp
        (f := fun y => (⟨t • y, ρ t y (T.symm y 1)⟩ : TotalSpace ℂ L)) (x := p) hact)
    let M : (Fin (n + 1) → ℂ) →L[ℂ] (Fin (n + 1) → ℂ) :=
      mfderiv 𝓘(ℂ, Fin (n + 1) → ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) (fun y : Y => t • y) p
    have hcompM : ∀ f : Y → ℂ, MDifferentiableAt 𝓘(ℂ, Fin (n + 1) → ℂ) 𝓘(ℂ) f p →
        (mfderiv 𝓘(ℂ, Fin (n + 1) → ℂ) 𝓘(ℂ) (fun y => f (t • y)) p :
            (Fin (n + 1) → ℂ) →L[ℂ] ℂ) =
          (mfderiv 𝓘(ℂ, Fin (n + 1) → ℂ) 𝓘(ℂ) f p : (Fin (n + 1) → ℂ) →L[ℂ] ℂ).comp M := by
      intro f hf
      have key : ∀ q : Y, q = p →
          (mfderiv 𝓘(ℂ, Fin (n + 1) → ℂ) 𝓘(ℂ) f q : (Fin (n + 1) → ℂ) →L[ℂ] ℂ) =
            mfderiv 𝓘(ℂ, Fin (n + 1) → ℂ) 𝓘(ℂ) f p := by
        intro q hq
        rw [hq]
      refine (mfderiv_comp_of_eq (x := p) hf (hm t x) htp).trans ?_
      exact congrArg (fun D : (Fin (n + 1) → ℂ) →L[ℂ] ℂ => D.comp M) (key _ htp)
    have hsM : (A x).comp M = a p • A x := by
      have heq : (fun y => s p (t • y)) =ᶠ[𝓝 p] fun y => a y * s p y := by
        filter_upwards [hev] with y hy
        show (T ⟨t • y, σ (t • y)⟩).2 = a y * (T ⟨y, σ y⟩).2
        rw [← hinv t y]
        exact hρa y hy.1 hy.2.1 (σ y)
      have h := hasMFDerivAt_mul_of_apply_eq_zero a (s p) p hac (hsd _ _ (hmem _))
        (hzero _ _ (hmem p))
      exact (hcompM (s p) (hsd _ _ (hmem _))).symm.trans (heq.mfderiv_eq.trans h.mfderiv)
    have hwM : (B x).comp M = ((t : ℂ)⁻¹) • B x := by
      have heq : (fun y => w (t • y)) =ᶠ[𝓝 p] fun y => ((t : ℂ)⁻¹) * w y := by
        filter_upwards [hev] with y hy
        exact hwt t y hy.2.2
      have h := hasMFDerivAt_mul_of_apply_eq_zero (fun _ => ((t : ℂ)⁻¹)) w p
        continuousAt_const (hwdiff _ (hjU x)) (hw0 x)
      exact (hcompM w (hwdiff _ (hjU x))).symm.trans (heq.mfderiv_eq.trans h.mfderiv)
    have hap : a p = (t : ℂ)⁻¹ := by
      have h1 : a p • A x = ((t : ℂ)⁻¹) • A x := by
        rw [← hsM, hcAB x, ContinuousLinearMap.smul_comp, hwM, smul_comm]
      have hA : A x ≠ 0 := hσd x
      exact smul_left_injective ℂ hA h1
    have hcoord : (T ⟨t • p, ρ t p (τ x)⟩).2 = (T ⟨p, ((t : ℂ)⁻¹) • τ x⟩).2 := by
      rw [hρa p (hmem _) htpmem (τ x), hap]
      exact ((T.linear ℂ (hmem p)).map_smul _ _).symm
    refine T.injOn (T.mem_source.mpr htpmem) (T.mem_source.mpr (hmem p)) ?_
    refine Prod.ext ?_ hcoord
    exact (T.coe_fst' (show (⟨t • p, ρ t p (τ x)⟩ : TotalSpace ℂ L).proj ∈ T.baseSet
        from htpmem)).trans (htp.trans (T.coe_fst'
      (show (⟨p, ((t : ℂ)⁻¹) • τ x⟩ : TotalSpace ℂ L).proj ∈ T.baseSet from hmem _)).symm)

end HodgeAtoms
