module

public import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Topology.UrysohnsLemma
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.MeasureTheory.Integral.ContinuousMap

public section

namespace HodgeAtoms

/-- Averaging a separating function over the circle produces a nowhere-zero
equivariant function of some nonzero integer weight at a moved point. -/
theorem borelCircleWeightFunction {M : Type} [TopologicalSpace M] [T2Space M]
    [NormalSpace M]
    [MulAction ℂˣ M] [ContinuousSMul ℂˣ M] {y : M} {s₀ : ℂˣ}
    (hs₀ : ‖(s₀ : ℂ)‖ = 1) (hmove : s₀ • y ≠ y) :
    ∃ (m : ℤ), m ≠ 0 ∧ ∃ f : C(M, ℂ),
      (∀ (s : ℂˣ), ‖(s : ℂ)‖ = 1 → ∀ x : M, f (s • x) = (s : ℂ) ^ m * f x) ∧ f y ≠ 0 := by
  classical
  haveI : Fact (0 < 2 * Real.pi) := ⟨by have h := Real.pi_pos; linarith⟩
  obtain ⟨φr, hφ0, hφ1, -⟩ := exists_continuous_zero_one_of_isClosed
    (s := {y}) (t := {s₀ • y}) isClosed_singleton isClosed_singleton
    (Set.disjoint_singleton.mpr hmove.symm)
  let φ : C(M, ℂ) := ⟨fun x => (φr x : ℂ), Complex.continuous_ofReal.comp φr.continuous⟩
  have hφy : φ y = 0 := by
    have h := hφ0 (Set.mem_singleton y)
    simpa [φ] using congrArg (fun r : ℝ => (r : ℂ)) h
  have hφsy : φ (s₀ • y) = 1 := by
    have h := hφ1 (Set.mem_singleton (s₀ • y))
    simpa [φ] using congrArg (fun r : ℝ => (r : ℂ)) h
  let unitOf : AddCircle (2 * Real.pi) → ℂˣ := fun θ =>
    Units.mk0 ((AddCircle.toCircle θ : ℂ)) (by
      have h1 : ‖((AddCircle.toCircle θ : Circle) : ℂ)‖ = 1 := Circle.norm_coe _
      exact fun h => by rw [h] at h1; simp at h1)
  have hunitOf_val : ∀ θ, ((unitOf θ : ℂˣ) : ℂ) =
      ((AddCircle.toCircle θ : Circle) : ℂ) := fun _ => rfl
  have hunitOf_cont : Continuous unitOf := by
    rw [Units.continuous_iff]
    constructor
    · exact continuous_subtype_val.comp AddCircle.continuous_toCircle
    · exact (continuous_subtype_val.comp AddCircle.continuous_toCircle).inv₀ (fun θ => by
        show ((AddCircle.toCircle θ : Circle) : ℂ) ≠ 0
        intro h
        have h1 := Circle.norm_coe (AddCircle.toCircle θ)
        rw [h] at h1
        simp at h1)
  have hunitOf_add : ∀ θ₁ θ₂ : AddCircle (2 * Real.pi),
      unitOf (θ₁ + θ₂) = unitOf θ₁ * unitOf θ₂ := by
    intro θ₁ θ₂
    apply Units.ext
    simp only [hunitOf_val, Units.val_mul]
    rw [← Circle.coe_mul, ← AddCircle.toCircle_add]
  have hunitOf_surj : ∀ s : ℂˣ, ‖(s : ℂ)‖ = 1 → ∃ θ, unitOf θ = s := by
    intro s hs
    let z : Circle := ⟨(s : ℂ), by
      rw [← SetLike.mem_coe, Submonoid.coe_unitSphere, Metric.mem_sphere, dist_eq_norm]
      simp [hs]⟩
    obtain ⟨θ, hθ⟩ := Circle.exp_surjective z
    refine ⟨(θ : AddCircle (2 * Real.pi)), Units.ext ?_⟩
    rw [hunitOf_val]
    have hcoe : ((AddCircle.toCircle (θ : AddCircle (2 * Real.pi)) : Circle) : ℂ) =
        Complex.exp (θ * Complex.I) := by
      have h := AddCircle.fourier_coe_apply' (T := 2 * Real.pi) (n := 1) (x := θ)
      simp only [one_zsmul] at h
      rw [h]
      have hπ : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (by have h2 := Real.pi_pos; linarith)
      congr 1
      field_simp [hπ]
      push_cast
      ring
    rw [hcoe, ← Circle.coe_exp, hθ]
  have hunitOf_zpow : ∀ (k : ℤ) (θ : AddCircle (2 * Real.pi)),
      ((unitOf θ : ℂˣ) : ℂ) ^ k = AddCircle.fourier k θ := by
    intro k θ
    rw [AddCircle.fourier_apply, AddCircle.toCircle_zsmul, Circle.coe_zpow, hunitOf_val]
  let g : AddCircle (2 * Real.pi) → ℂ := fun θ => φ (unitOf θ • y)
  have hg_cont : Continuous g := φ.continuous.comp (hunitOf_cont.smul continuous_const)
  have hcoeff : ∀ k : ℤ, AddCircle.fourierCoeff g k =
      ∫ θ : AddCircle (2 * Real.pi), ((unitOf θ : ℂˣ) : ℂ) ^ (-k) * g θ
        ∂AddCircle.haarAddCircle := by
    intro k
    rw [AddCircle.fourierCoeff]
    refine MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun θ => ?_)
    show AddCircle.fourier (-k) θ • g θ = ((unitOf θ : ℂˣ) : ℂ) ^ (-k) * g θ
    rw [smul_eq_mul, ← hunitOf_zpow]
  obtain ⟨m, hm, hfm⟩ : ∃ m : ℤ, m ≠ 0 ∧ AddCircle.fourierCoeff g m ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg_cont.continuousOn
    have hg_mem : MeasureTheory.MemLp g 2 AddCircle.haarAddCircle :=
      MeasureTheory.MemLp.of_bound hg_cont.aestronglyMeasurable C
        (MeasureTheory.ae_of_all _ fun θ => hC θ (Set.mem_univ θ))
    let G : MeasureTheory.Lp ℂ 2 AddCircle.haarAddCircle := hg_mem.toLp g
    have hG_ae : (G : AddCircle (2 * Real.pi) → ℂ) =ᵐ[AddCircle.haarAddCircle] g :=
      MeasureTheory.MemLp.coeFn_toLp hg_mem
    have hrepr : ∀ i : ℤ, AddCircle.fourierBasis.repr G i =
        if i = 0 then AddCircle.fourierCoeff g 0 else 0 := by
      intro i
      rw [AddCircle.fourierBasis_repr, AddCircle.fourierCoeff_congr_ae hG_ae]
      by_cases hi : i = 0
      · simp [hi]
      · simp [hi, hcon i hi]
    have hb : ∀ i : ℤ, AddCircle.fourierBasis (T := 2 * Real.pi) i =
        AddCircle.fourierLp (T := 2 * Real.pi) 2 i :=
      fun i => congrFun AddCircle.coe_fourierBasis i
    have hG_eq : G = AddCircle.fourierCoeff g 0 • AddCircle.fourierBasis 0 := by
      apply AddCircle.fourierBasis.repr.injective
      ext i
      rw [hrepr i]
      by_cases hi : i = 0
      · subst hi
        simp [HilbertBasis.repr_apply_apply, inner_smul_right, hb,
          (AddCircle.orthonormal_fourier (T := 2 * Real.pi)).1]
      · simp [hi, HilbertBasis.repr_apply_apply, inner_smul_right, hb,
          orthonormal_iff_ite.mp AddCircle.orthonormal_fourier]
    have hbasis_ae : ((AddCircle.fourierBasis 0 :
          MeasureTheory.Lp ℂ 2 AddCircle.haarAddCircle) : AddCircle (2 * Real.pi) → ℂ)
        =ᵐ[AddCircle.haarAddCircle] fun _ => 1 := by
      filter_upwards [AddCircle.coeFn_fourierLp 2 0] with θ hθ
      have h1 : ((AddCircle.fourierBasis 0 :
            MeasureTheory.Lp ℂ 2 AddCircle.haarAddCircle) : AddCircle (2 * Real.pi) → ℂ) θ =
          (AddCircle.fourierLp 2 0 : AddCircle (2 * Real.pi) → ℂ) θ := by rw [hb 0]
      rw [h1, hθ, AddCircle.fourier_zero]
    have hconst : g =ᵐ[AddCircle.haarAddCircle]
        fun _ => AddCircle.fourierCoeff g 0 := by
      filter_upwards [hG_ae, MeasureTheory.Lp.coeFn_smul
        (AddCircle.fourierCoeff g 0) (AddCircle.fourierBasis 0), hbasis_ae]
        with θ h1 h2 h3
      rw [← h1, hG_eq, h2, Pi.smul_apply, smul_eq_mul, h3, mul_one]
    have hgconst : ∀ θ, g θ = AddCircle.fourierCoeff g 0 := by
      intro θ
      by_contra hne
      have hopen : IsOpen (g ⁻¹' {AddCircle.fourierCoeff g 0}ᶜ) :=
        isOpen_compl_singleton.preimage hg_cont
      have hmem : θ ∈ g ⁻¹' {AddCircle.fourierCoeff g 0}ᶜ := hne
      have hpos : 0 < AddCircle.haarAddCircle (g ⁻¹' {AddCircle.fourierCoeff g 0}ᶜ) :=
        hopen.measure_pos (μ := AddCircle.haarAddCircle) ⟨θ, hmem⟩
      have hzero : AddCircle.haarAddCircle (g ⁻¹' {AddCircle.fourierCoeff g 0}ᶜ) = 0 := by
        have h := (MeasureTheory.ae_iff).mp hconst
        exact h
      exact absurd hzero (ne_of_gt hpos)
    obtain ⟨θ₀, hθ₀⟩ := hunitOf_surj s₀ hs₀
    have hg0 : g 0 = 0 := by
      have h1 : unitOf 0 = 1 := by
        apply Units.ext
        rw [hunitOf_val]
        exact AddCircle.fourier_zero'
      show φ (unitOf 0 • y) = 0
      rw [h1, one_smul]
      exact hφy
    have hgθ₀ : g θ₀ = 1 := by
      show φ (unitOf θ₀ • y) = 1
      rw [hθ₀]
      exact hφsy
    have h0 := hgconst 0
    have hθ := hgconst θ₀
    rw [hg0] at h0
    rw [hgθ₀] at hθ
    have h01 : (0 : ℂ) = 1 := h0.trans hθ.symm
    exact zero_ne_one h01
  let f : C(M, ℂ) := ⟨fun x => ∫ θ : AddCircle (2 * Real.pi),
      ((unitOf θ ^ (-m) : ℂˣ) : ℂ) * φ (unitOf θ • x) ∂AddCircle.haarAddCircle, by
    refine TauCeti.continuous_parametric_integral_of_compactSpace
      AddCircle.haarAddCircle ?_
    apply Continuous.mul
    · fun_prop
    · exact φ.continuous.comp
        ((hunitOf_cont.comp continuous_snd).smul continuous_fst)⟩
  have hf_apply : ∀ x, f x = ∫ θ : AddCircle (2 * Real.pi),
      ((unitOf θ ^ (-m) : ℂˣ) : ℂ) * φ (unitOf θ • x) ∂AddCircle.haarAddCircle :=
    fun _ => rfl
  refine ⟨m, hm, f, ?_, ?_⟩
  · intro s hs x
    obtain ⟨θs, hθs⟩ := hunitOf_surj s hs
    have hpow : ∀ a : ℂˣ, (((a * s⁻¹) ^ (-m) : ℂˣ) : ℂ) =
        ((a ^ (-m) : ℂˣ) : ℂ) * (s : ℂ) ^ m := by
      intro a
      have h1 : (a * s⁻¹) ^ (-m) = a ^ (-m) * s ^ m := by
        rw [mul_zpow, inv_zpow', neg_neg]
      rw [h1, Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val]
    have hunitOf_sub : ∀ u : AddCircle (2 * Real.pi),
        unitOf (u - θs) = unitOf u * s⁻¹ := by
      intro u
      have hneg1 : unitOf (-θs) = (unitOf θs)⁻¹ := by
        apply Units.ext
        rw [hunitOf_val, Units.val_inv_eq_inv_val, hunitOf_val,
          show (-θs) = (-1 : ℤ) • θs by simp, AddCircle.toCircle_zsmul, zpow_neg_one,
          Circle.coe_inv_eq_conj]
        apply eq_inv_of_mul_eq_one_left
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
        norm_num
      rw [sub_eq_add_neg, hunitOf_add, hneg1, hθs]
    have hstep1 : (∫ θ : AddCircle (2 * Real.pi),
          ((unitOf θ ^ (-m) : ℂˣ) : ℂ) * φ (unitOf θ • (s • x))
            ∂AddCircle.haarAddCircle) =
        ∫ u : AddCircle (2 * Real.pi), ((unitOf (u - θs) ^ (-m) : ℂˣ) : ℂ) *
          φ (unitOf u • x) ∂AddCircle.haarAddCircle := by
      have hF : ∀ θ : AddCircle (2 * Real.pi),
          ((unitOf θ ^ (-m) : ℂˣ) : ℂ) * φ (unitOf θ • (s • x)) =
          (fun u => ((unitOf (u - θs) ^ (-m) : ℂˣ) : ℂ) * φ (unitOf u • x)) (θ + θs) := by
        intro θ
        have hsmul : unitOf θ • (s • x) = unitOf (θ + θs) • x := by
          rw [← hθs, ← mul_smul, ← hunitOf_add]
        show ((unitOf θ ^ (-m) : ℂˣ) : ℂ) * φ (unitOf θ • (s • x)) =
          ((unitOf (θ + θs - θs) ^ (-m) : ℂˣ) : ℂ) * φ (unitOf (θ + θs) • x)
        rw [add_sub_cancel_right, hsmul]
      rw [MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ hF)]
      show (∫ a : AddCircle (2 * Real.pi), ((unitOf (a + θs - θs) ^ (-m) : ℂˣ) : ℂ) *
          φ (unitOf (a + θs) • x) ∂AddCircle.haarAddCircle) =
        ∫ u : AddCircle (2 * Real.pi), ((unitOf (u - θs) ^ (-m) : ℂˣ) : ℂ) *
          φ (unitOf u • x) ∂AddCircle.haarAddCircle
      exact MeasureTheory.integral_add_right_eq_self
        (fun u => ((unitOf (u - θs) ^ (-m) : ℂˣ) : ℂ) * φ (unitOf u • x)) θs
    calc f (s • x) = ∫ u : AddCircle (2 * Real.pi),
          ((unitOf u ^ (-m) : ℂˣ) : ℂ) * φ (unitOf u • x) * (s : ℂ) ^ m
            ∂AddCircle.haarAddCircle := by
          rw [hf_apply, hstep1]
          refine MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun u => ?_)
          show ((unitOf (u - θs) ^ (-m) : ℂˣ) : ℂ) * φ (unitOf u • x) =
            ((unitOf u ^ (-m) : ℂˣ) : ℂ) * φ (unitOf u • x) * (s : ℂ) ^ m
          rw [hunitOf_sub u, hpow]
          ring
      _ = (s : ℂ) ^ m * f x := by
          rw [MeasureTheory.integral_mul_const, mul_comm, hf_apply]
  · have hfy2 : f y = AddCircle.fourierCoeff g m := by
      rw [hf_apply, hcoeff m]
      refine MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun θ => ?_)
      show ((unitOf θ ^ (-m) : ℂˣ) : ℂ) * φ (unitOf θ • y) =
        ((unitOf θ : ℂˣ) : ℂ) ^ (-m) * g θ
      rw [Units.val_zpow_eq_zpow_val]
    rw [hfy2]
    exact hfm

end HodgeAtoms
