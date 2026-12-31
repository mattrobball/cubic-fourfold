module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Basic

/-!
# Smooth exponential kernel

For a complex-valued function `f`, `exp(2πi f(x)) = 1` for all `x` iff `f` is
integer-valued. A continuous integer-valued function is locally constant (by
discreteness of `ℤ`), and a locally constant function on a manifold is smooth.

This formalizes three facts:
1. `exp(2πi w) = 1 ↔ w ∈ ℤ` for `w : ℂ`, via `Complex.exp_eq_one_iff`;
2. a continuous integer-valued function is locally constant;
3. a locally constant function on a manifold is `ContMDiffOn` at `⊤`.

The three facts are proved as proof-local `have`s so that the node carries
exactly one tagged declaration.
-/

public noncomputable section

open Filter
open scoped Topology Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Main statement: the smooth exponential kernel. For a continuous `f` on a
manifold, `exp(2πi f) = 1` everywhere iff `f` is locally constant and
integer-valued; such functions are smooth. -/
@[blueprint "ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.exponential_sequence_c1_singular_comparison.holomorphic_smooth_exponential_boundary_naturality.inclusion_morphism_of_exponential_sequences.smooth_exponential_kernel"]
theorem smooth_exponential_kernel {f : M → ℂ} (hf : Continuous f) :
    ((∀ x, Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * f x) = 1) ↔
      (IsLocallyConstant f ∧ ∀ x, ∃ n : ℤ, f x = ↑n)) ∧
    (∀ g : M → ℂ, IsLocallyConstant g → ContMDiffOn I 𝓘(ℝ, ℂ) ⊤ g Set.univ) := by
  -- Fact 1: `exp(2πi f(x)) = 1` for all `x` iff `f` is integer-valued.
  have exp_iff : (∀ x, Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * f x) = 1) ↔
      (∀ x, ∃ n : ℤ, f x = ↑n) := by
    constructor
    · intro h x
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (h x)
      refine ⟨n, mul_left_cancel₀ Complex.two_pi_I_ne_zero ?_⟩
      rw [hn]; ring
    · intro h x
      obtain ⟨n, hn⟩ := h x
      rw [Complex.exp_eq_one_iff]
      exact ⟨n, by rw [hn]; ring⟩
  -- Fact 2: a continuous integer-valued function is locally constant.
  have loc_const : (∀ x, ∃ n : ℤ, f x = ↑n) → IsLocallyConstant f := by
    intro h
    have hnorm : ∀ k : ℤ, |((k : ℝ))| = ‖((k : ℂ))‖ := by
      intro k
      simp
    rw [IsLocallyConstant.iff_isOpen_fiber]
    intro c
    by_cases hc : ∃ n : ℤ, c = ↑n
    · obtain ⟨n, rfl⟩ := hc
      have heq : f ⁻¹' {(↑n : ℂ)} = f ⁻¹' (Metric.ball (↑n : ℂ) (1 / 2)) := by
        ext y
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Metric.mem_ball]
        constructor
        · intro hfy
          rw [hfy, dist_self]
          norm_num
        · intro hdist
          obtain ⟨m, hm⟩ := h y
          have hmn : m = n := by
            by_contra hne
            have hne' : (m - n : ℤ) ≠ 0 := sub_ne_zero.mpr hne
            have hge : (1 : ℝ) ≤ ‖((m - n : ℤ) : ℂ)‖ := by
              have h1 : (1 : ℤ) ≤ |m - n| := Int.one_le_abs hne'
              have h2 : (1 : ℝ) ≤ |(((m - n : ℤ)) : ℝ)| := by
                rw [← Int.cast_abs]
                exact_mod_cast h1
              rw [← hnorm (m - n)]
              exact h2
            have hlt : ‖((m - n : ℤ) : ℂ)‖ < 1 / 2 := by
              have e : ((m - n : ℤ) : ℂ) = (m : ℂ) - (n : ℂ) := by push_cast; ring
              rw [e, ← dist_eq_norm, ← hm]
              exact hdist
            linarith
          rw [hmn] at hm
          exact hm
      rw [heq]
      exact hf.isOpen_preimage _ Metric.isOpen_ball
    · have hempty : f ⁻¹' {c} = ∅ := by
        ext y
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false]
        intro hcy
        obtain ⟨n, hn⟩ := h y
        exact hc ⟨n, by rw [← hcy, hn]⟩
      rw [hempty]
      exact isOpen_empty
  -- Fact 3: a locally constant function on a manifold is smooth.
  have smooth_of_loc : ∀ g : M → ℂ, IsLocallyConstant g →
      ContMDiffOn I 𝓘(ℝ, ℂ) ⊤ g Set.univ := by
    intro g hg x hx
    obtain ⟨U, hUopen, hxU, hconst⟩ := hg.exists_open x
    have step1 : ContMDiffWithinAt I 𝓘(ℝ, ℂ) ⊤ g (Set.univ ∩ U) x := by
      have hconst' : ContMDiffWithinAt I 𝓘(ℝ, ℂ) ⊤ (fun _ => g x) (Set.univ ∩ U) x :=
        contMDiffWithinAt_const
      refine hconst'.congr ?_ ?_
      · intro y hy
        exact hconst y hy.2
      · rfl
    have heq : Set.univ ∩ U =ᶠ[𝓝 x] (Set.univ : Set M) := by
      filter_upwards [hUopen.mem_nhds hxU] with y hy
      simp [hy]
    exact step1.congr_set heq
  constructor
  · constructor
    · intro h
      have hint := exp_iff.mp h
      exact ⟨loc_const hint, hint⟩
    · rintro ⟨-, hint⟩
      exact exp_iff.mpr hint
  · exact smooth_of_loc
