module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Geometry.Manifold.Algebra.Monoid

public noncomputable section

open scoped Topology Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Smooth local logarithm: on a real manifold, a nowhere-zero smooth `g` admits,
near each `x`, a smooth `f` with `exp(2πi f) = g`. -/
@[blueprint "ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.exponential_sequence_c1_singular_comparison.holomorphic_smooth_exponential_boundary_naturality.inclusion_morphism_of_exponential_sequences.smooth_local_logarithm"]
theorem smooth_local_logarithm
    {U : Set M} (hU : IsOpen U)
    {g : M → ℂ} (hg : ContMDiffOn I 𝓘(ℝ, ℂ) ∞ g U)
    (hg_ne : ∀ y ∈ U, g y ≠ 0)
    {x : M} (hx : x ∈ U) :
    ∃ (V : Set M) (f : M → ℂ), IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      ContMDiffOn I 𝓘(ℝ, ℂ) ∞ f V ∧
      ∀ y ∈ V, Complex.exp ((2 * ↑Real.pi * Complex.I) * f y) = g y := by
  -- a := g x ≠ 0.
  set a := g x with ha_def
  have ha_ne : a ≠ 0 := hg_ne x hx
  -- The division map z ↦ z / a is smooth (continuous linear).
  have hdiv_smooth : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z : ℂ => z / a) Set.univ := by
    have h1 : ContDiffOn ℝ ∞ (fun z : ℂ => z / a) Set.univ := by
      let L : ℂ →L[ℝ] ℂ := a⁻¹ • ContinuousLinearMap.id ℝ ℂ
      have hL : (fun z : ℂ => z / a) = ⇑L := by
        ext z
        simp [L, div_eq_mul_inv, mul_comm]
      rw [hL]
      exact L.contDiff.contDiffOn
    exact h1.contMDiffOn
  -- h y := g y / a is ContMDiffOn U, with h x = 1.
  have hh : ContMDiffOn I 𝓘(ℝ, ℂ) ∞ (fun y => g y / a) U := by
    have hcomp := hdiv_smooth.comp hg (Set.subset_univ _)
    simpa [Function.comp_def] using hcomp
  have hx_h1 : g x / a = 1 := div_self ha_ne
  have hh_cont : ContinuousOn (fun y => g y / a) U := hh.continuousOn
  -- Obtain open V with x ∈ V, V ⊆ U, and g y / a ∈ slitPlane for y ∈ V.
  obtain ⟨V, hV_open, hxV, hV_sub, hV_mem⟩ :
      ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ V ⊆ (fun y => g y / a) ⁻¹' Complex.slitPlane := by
    have h1 : ContinuousWithinAt (fun y => g y / a) U x := hh_cont x hx
    have h2 : Complex.slitPlane ∈ 𝓝 (g x / a) :=
      Complex.isOpen_slitPlane.mem_nhds (by rw [hx_h1]; exact Complex.one_mem_slitPlane)
    have h3 : (fun y => g y / a) ⁻¹' Complex.slitPlane ∈ 𝓝[U] x :=
      h1.preimage_mem_nhdsWithin h2
    rw [mem_nhdsWithin] at h3
    obtain ⟨V₀, hV₀_open, hxV₀, hV₀_sub⟩ := h3
    exact ⟨V₀ ∩ U, hV₀_open.inter hU, ⟨hxV₀, hx⟩, Set.inter_subset_right,
      fun y hy => hV₀_sub ⟨hy.1, hy.2⟩⟩
  have hmem : ∀ y ∈ V, g y / a ∈ Complex.slitPlane := fun y hy => hV_mem hy
  have hne : ∀ y ∈ V, g y / a ≠ 0 := by
    intro y hy
    exact div_ne_zero (hg_ne y (hV_sub hy)) ha_ne
  have hhV : ContMDiffOn I 𝓘(ℝ, ℂ) ∞ (fun y => g y / a) V := hh.mono hV_sub
  -- log ∘ h is ContMDiffOn V via composition.
  have hlog : ContMDiffOn I 𝓘(ℝ, ℂ) ∞ (fun y => Complex.log (g y / a)) V := by
    have hlog_smooth : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Complex.log Complex.slitPlane := by
      have h1 : ContDiffOn ℝ ∞ Complex.log Complex.slitPlane := by
        intro z hz
        exact (ContDiffAt.restrict_scalars ℝ (Complex.contDiffAt_log hz)).contDiffWithinAt
      exact h1.contMDiffOn
    have hcomp := hlog_smooth.comp hhV (fun y hy => hmem y hy)
    simpa [Function.comp_def] using hcomp
  -- f y := (log (h y) + log a) / (2πi): smooth.
  set c : ℂ := (2 * ↑Real.pi * Complex.I) with hc_def
  have hadd : ContMDiffOn I 𝓘(ℝ, ℂ) ∞
      (fun y => Complex.log (g y / a) + Complex.log a) V :=
    hlog.add (contMDiffOn_const (c := Complex.log a))
  have hf_smooth : ContMDiffOn I 𝓘(ℝ, ℂ) ∞
      (fun y => (Complex.log (g y / a) + Complex.log a) / c) V := by
    -- Division by constant c via composition with smooth z ↦ z / c.
    have hdiv_c : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z : ℂ => z / c) Set.univ := by
      have h1 : ContDiffOn ℝ ∞ (fun z : ℂ => z / c) Set.univ := by
        let L : ℂ →L[ℝ] ℂ := c⁻¹ • ContinuousLinearMap.id ℝ ℂ
        have hL : (fun z : ℂ => z / c) = ⇑L := by
          ext z
          simp [L, div_eq_mul_inv, mul_comm]
        rw [hL]
        exact L.contDiff.contDiffOn
      exact h1.contMDiffOn
    have hcomp := hdiv_c.comp hadd (Set.subset_univ _)
    simpa [Function.comp_def] using hcomp
  -- Exponential identity.
  have hexp : ∀ y ∈ V, Complex.exp (c * ((Complex.log (g y / a) + Complex.log a) / c)) = g y := by
    intro y hy
    have hc_ne : c ≠ 0 := Complex.two_pi_I_ne_zero
    have h1 : c * ((Complex.log (g y / a) + Complex.log a) / c)
        = Complex.log (g y / a) + Complex.log a := by
      field_simp
    rw [h1, Complex.exp_add, Complex.exp_log (hne y hy), Complex.exp_log ha_ne]
    field_simp
  exact ⟨V, fun y => (Complex.log (g y / a) + Complex.log a) / c,
    hV_open, hxV, hV_sub, hf_smooth, fun y hy => by
      have h := hexp y hy
      simpa [hc_def] using h⟩
