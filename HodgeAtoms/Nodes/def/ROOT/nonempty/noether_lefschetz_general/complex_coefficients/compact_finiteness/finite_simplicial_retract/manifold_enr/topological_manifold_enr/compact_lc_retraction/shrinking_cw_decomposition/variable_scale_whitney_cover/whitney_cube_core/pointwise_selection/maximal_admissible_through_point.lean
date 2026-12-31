module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.BoxIntegral.Box.Basic
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.compact_finiteness.finite_simplicial_retract.manifold_enr.topological_manifold_enr.compact_lc_retraction.shrinking_cw_decomposition.variable_scale_whitney_cover.whitney_cube_core.pointwise_selection.dyadic_parent_geometry

public section

open Set Metric Filter

namespace HodgeAtoms

@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_coefficients.compact_finiteness.finite_simplicial_retract.manifold_enr.topological_manifold_enr.compact_lc_retraction.shrinking_cw_decomposition.variable_scale_whitney_cover.whitney_cube_core.pointwise_selection.maximal_admissible_through_point.small_scale_admissible_cube"]
theorem exists_small_admissible_whitney_cube
    (n : ℕ) (hn : 0 < n)
    (B : (ℤ × (Fin n → ℤ)) → BoxIntegral.Box (Fin n))
    (hLower : ∀ p j, (B p).lower j = (p.2 j : ℝ) * (2 : ℝ) ^ p.1)
    (hUpper : ∀ p j, (B p).upper j = ((p.2 j : ℝ) + 1) * (2 : ℝ) ^ p.1)
    (A : Set (EuclideanSpace ℝ (Fin n))) (hA : IsClosed A) (hAne : A.Nonempty)
    (x : EuclideanSpace ℝ (Fin n)) (hx : x ∉ A) :
    ∃ p, x ∈ (WithLp.ofLp ⁻¹' BoxIntegral.Box.Icc (B p)) ∧
      ∀ y ∈ (WithLp.ofLp ⁻¹' BoxIntegral.Box.Icc (B p)), ∀ a : A,
    Metric.diam ((WithLp.ofLp ⁻¹' BoxIntegral.Box.Icc (B p)) : Set (EuclideanSpace ℝ (Fin n))) ≤ Dist.dist y a.1 := by
  classical
  have _hAne' := hAne
  have hopen : IsOpen Aᶜ := hA.isOpen_compl
  obtain ⟨ε, hε, hball⟩ := (Metric.isOpen_iff.mp hopen) x hx
  have hsep : ∀ a : A, ε ≤ dist x a.1 := by
    intro a
    by_contra h
    have ha : a.1 ∈ ball x ε := by
      rw [Metric.mem_ball, dist_comm]
      exact lt_of_not_ge h
    exact (hball ha) a.property
  let c : ℝ := 2 * Real.sqrt n
  have hc : 0 < c := by
    dsimp [c]
    positivity
  have hlim : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ m) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨m, hm⟩ := hlim.eventually (Iio_mem_nhds (div_pos hε hc)) |>.exists
  let s : ℝ := (2 : ℝ) ^ (-(m : ℤ))
  let p : ℤ × (Fin n → ℤ) := (-(m : ℤ), fun j => Int.floor (x.ofLp j / s))
  have hs : 0 < s := by
    dsimp [s]
    exact zpow_pos (by norm_num) _
  have hsmall : c * s < ε := by
    have hm' : s < ε / c := by simpa [s] using hm
    calc
      c * s = s * c := mul_comm _ _
      _ < ε := (lt_div_iff₀ hc).mp hm'
  let D : Set (EuclideanSpace ℝ (Fin n)) :=
    WithLp.ofLp ⁻¹' BoxIntegral.Box.Icc (B p)
  have hxD : x ∈ D := by
    change (B p).lower ≤ WithLp.ofLp x ∧ WithLp.ofLp x ≤ (B p).upper
    constructor
    · intro j
      rw [hLower]
      dsimp [p]
      calc
        (Int.floor (x.ofLp j / s) : ℝ) * s ≤ (x.ofLp j / s) * s :=
          mul_le_mul_of_nonneg_right (Int.floor_le (x.ofLp j / s)) hs.le
        _ = x.ofLp j := div_mul_cancel₀ _ hs.ne'
    · intro j
      rw [hUpper]
      dsimp [p]
      calc
        x.ofLp j = (x.ofLp j / s) * s := (div_mul_cancel₀ _ hs.ne').symm
        _ ≤ ((Int.floor (x.ofLp j / s) : ℝ) + 1) * s :=
          mul_le_mul_of_nonneg_right (Int.lt_floor_add_one _).le hs.le
  have hdiam_formula : Metric.diam D = dist (WithLp.toLp 2 (B p).upper)
      (WithLp.toLp 2 (B p).lower) := by
    have hcompact : IsCompact D :=
      (PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).isClosedEmbedding.isCompact_preimage
        (B p).isCompact_Icc
    apply le_antisymm
    · apply Metric.diam_le_of_forall_dist_le dist_nonneg
      intro y hy z hz
      change WithLp.ofLp y ∈ BoxIntegral.Box.Icc (B p) at hy
      change WithLp.ofLp z ∈ BoxIntegral.Box.Icc (B p) at hz
      rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
      apply Real.sqrt_le_sqrt
      apply Finset.sum_le_sum
      intro j hj
      have hyj : WithLp.ofLp y j ∈ Set.Icc ((B p).lower j) ((B p).upper j) :=
        ⟨hy.1 j, hy.2 j⟩
      have hzj : WithLp.ofLp z j ∈ Set.Icc ((B p).lower j) ((B p).upper j) :=
        ⟨hz.1 j, hz.2 j⟩
      have hcoord := Real.dist_le_of_mem_Icc hyj hzj
      have hspan : (B p).upper j - (B p).lower j =
          dist ((WithLp.toLp 2 (B p).upper).ofLp j)
            ((WithLp.toLp 2 (B p).lower).ofLp j) := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ((B p).lower_le_upper j))]
      have hcoord2 : dist (WithLp.ofLp y j) (WithLp.ofLp z j) ≤
          dist ((WithLp.toLp 2 (B p).upper).ofLp j)
            ((WithLp.toLp 2 (B p).lower).ofLp j) := by
        calc
          _ = |WithLp.ofLp y j - WithLp.ofLp z j| := Real.dist_eq _ _
          _ ≤ (B p).upper j - (B p).lower j := hcoord
          _ = _ := hspan
      gcongr
    · apply Metric.dist_le_diam_of_mem hcompact.isBounded
      · change WithLp.ofLp (WithLp.toLp 2 (B p).upper) ∈ BoxIntegral.Box.Icc (B p)
        simp only [BoxIntegral.Box.upper_mem_Icc]
      · change WithLp.ofLp (WithLp.toLp 2 (B p).lower) ∈ BoxIntegral.Box.Icc (B p)
        simp only [BoxIntegral.Box.lower_mem_Icc]
  have hside (j : Fin n) : (B p).upper j - (B p).lower j = s := by
    rw [hUpper p j, hLower p j]
    dsimp [p]
    ring
  have hdiam : Metric.diam D = Real.sqrt n * s := by
    rw [hdiam_formula, EuclideanSpace.dist_eq]
    have hcoord (j : Fin n) : dist ((B p).upper j) ((B p).lower j) = s := by
      rw [Real.dist_eq, hside j]
      exact abs_of_nonneg hs.le
    simp_rw [hcoord]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp only [nsmul_eq_mul]
    rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq_eq_abs, abs_of_nonneg hs.le]
  have hdiam_small : Metric.diam D < ε / 2 := by
    rw [hdiam]
    dsimp [c] at hsmall
    nlinarith [Real.sqrt_nonneg (n : ℝ)]
  refine ⟨p, hxD, ?_⟩
  intro y hy a
  have hyD : y ∈ D := hy
  have hdist_diam : dist x y ≤ Metric.diam D :=
    Metric.dist_le_diam_of_mem (by
      exact (PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).isClosedEmbedding.isCompact_preimage
        (B p).isCompact_Icc |>.isBounded) hxD hyD
  have htriangle : dist x a.1 ≤ dist x y + dist y a.1 := dist_triangle x y a.1
  have hlower : ε / 2 ≤ dist y a.1 := by
    nlinarith [hsep a, hdiam_small, hdist_diam, htriangle]
  exact hdiam_small.le.trans hlower

@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_coefficients.compact_finiteness.finite_simplicial_retract.manifold_enr.topological_manifold_enr.compact_lc_retraction.shrinking_cw_decomposition.variable_scale_whitney_cover.whitney_cube_core.pointwise_selection.maximal_admissible_through_point.maximal_parent_extension"]
theorem exists_maximal_admissible_parent_extension
    (n : ℕ) (hn : 0 < n)
    (B : (ℤ × (Fin n → ℤ)) → BoxIntegral.Box (Fin n))
    (hLower : ∀ p j, (B p).lower j = (p.2 j : ℝ) * (2 : ℝ) ^ p.1)
    (hUpper : ∀ p j, (B p).upper j = ((p.2 j : ℝ) + 1) * (2 : ℝ) ^ p.1)
    (A : Set (EuclideanSpace ℝ (Fin n))) (hAne : A.Nonempty)
    (x : EuclideanSpace ℝ (Fin n)) (p₀ : ℤ × (Fin n → ℤ))
    (hx₀ : x ∈ (WithLp.ofLp ⁻¹' BoxIntegral.Box.Icc (B p₀)))
    (hp₀ : ∀ y ∈ (WithLp.ofLp ⁻¹' BoxIntegral.Box.Icc (B p₀)), ∀ a : A,
      Metric.diam ((WithLp.ofLp ⁻¹' BoxIntegral.Box.Icc (B p₀)) : Set (EuclideanSpace ℝ (Fin n))) ≤ Dist.dist y a.1) :
    let D : (ℤ × (Fin n → ℤ)) → Set (EuclideanSpace ℝ (Fin n)) :=
      fun p => WithLp.ofLp ⁻¹' BoxIntegral.Box.Icc (B p)
    let parent : (ℤ × (Fin n → ℤ)) → (ℤ × (Fin n → ℤ)) :=
      fun p => (p.1 + 1, fun j => p.2 j / 2)
    let admissible : (ℤ × (Fin n → ℤ)) → Prop :=
      fun p => ∀ y ∈ D p, ∀ a : A, Metric.diam (D p) ≤ Dist.dist y a.1
    ∃ p, x ∈ D p ∧ admissible p ∧ ¬ admissible (parent p) := by
  classical
  intro D parent admissible
  let chain : ℕ → ℤ × (Fin n → ℤ) := Nat.rec p₀ (fun _ p => parent p)
  have hgeom :=
    whitney_dyadic_parent_geometry n hn B hLower hUpper
  have hpositive : 0 < Metric.diam (D p₀) := (hgeom p₀).1
  have hcontains : ∀ k, x ∈ D (chain k) := by
    intro k
    induction k with
    | zero => exact hx₀
    | succ k ih =>
        change (WithLp.ofLp x) ∈ BoxIntegral.Box.Icc (B (chain k)) at ih
        change (WithLp.ofLp x) ∈ BoxIntegral.Box.Icc (B (parent (chain k)))
        exact (hgeom (chain k)).2.1 ih
  have hdiameter : ∀ k,
      Metric.diam (D (chain k)) = (2 : ℝ) ^ k * Metric.diam (D p₀) := by
    intro k
    induction k with
    | zero => simp [chain]
    | succ k ih =>
        rw [show chain (k + 1) = parent (chain k) by rfl,
          (hgeom (chain k)).2.2, ih, pow_succ]
        ring
  have hgrowth :
      Tendsto (fun k : ℕ => (2 : ℝ) ^ k * Metric.diam (D p₀)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_mul_const
      hpositive
  obtain ⟨a, ha⟩ := hAne
  obtain ⟨N, hN⟩ := hgrowth.eventually_gt_atTop (dist x a) |>.exists
  have hbadN : ¬ admissible (chain N) := by
    intro hgood
    have hle := hgood x (hcontains N) ⟨a, ha⟩
    rw [hdiameter N] at hle
    exact (not_le_of_gt hN) hle
  let bad : ℕ → Prop := fun k => ¬ admissible (chain k)
  obtain ⟨m, hm_bad, hm_min⟩ := Nat.findX (p := bad) ⟨N, hbadN⟩
  have hmpos : 0 < m := by
    by_contra h
    have hmzero : m = 0 := Nat.eq_zero_of_not_pos h
    subst m
    exact hm_bad (by simpa [bad, chain, admissible, D, Dist.dist] using hp₀)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hmpos)
  refine ⟨chain k, hcontains k, ?_, ?_⟩
  · by_contra hbad
    exact hm_min k (Nat.lt_succ_self k) (by simpa [bad] using hbad)
  · simpa [chain, bad] using hm_bad
/- Hatcher's dyadic cubes give a locally finite CW structure on the complement.  The
positive-dimensional cell sizes are comparable to their distance from the compact set,
and all cell diameters tend to zero near it. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_coefficients.compact_finiteness.finite_simplicial_retract.manifold_enr.topological_manifold_enr.compact_lc_retraction.shrinking_cw_decomposition.variable_scale_whitney_cover.whitney_cube_core.pointwise_selection.maximal_admissible_through_point"]
theorem whitney_maximal_admissible_through_point
    (n : ℕ) (hn : 0 < n)
    (B : (ℤ × (Fin n → ℤ)) → BoxIntegral.Box (Fin n))
    (hLower : ∀ p j, (B p).lower j = (p.2 j : ℝ) * (2 : ℝ) ^ p.1)
    (hUpper : ∀ p j, (B p).upper j = ((p.2 j : ℝ) + 1) * (2 : ℝ) ^ p.1)
    (A : Set (EuclideanSpace ℝ (Fin n))) (hA : IsClosed A) (hAne : A.Nonempty)
    (x : EuclideanSpace ℝ (Fin n)) (hx : x ∉ A) :
    let D : (ℤ × (Fin n → ℤ)) → Set (EuclideanSpace ℝ (Fin n)) := fun p => WithLp.ofLp ⁻¹' BoxIntegral.Box.Icc (B p)
    let parent : (ℤ × (Fin n → ℤ)) → (ℤ × (Fin n → ℤ)) := fun p => (p.1 + 1, fun j => p.2 j / 2)
    let admissible : (ℤ × (Fin n → ℤ)) → Prop := fun p => ∀ y ∈ D p, ∀ a : A, Metric.diam (D p) ≤ dist y a.1
    ∃ p, x ∈ D p ∧ admissible p ∧ ¬ admissible (parent p) := by
  intro D parent admissible
  obtain ⟨p₀, hx₀, hp₀⟩ :=
    exists_small_admissible_whitney_cube n hn B hLower hUpper A hA hAne x hx
  exact exists_maximal_admissible_parent_extension
    n hn B hLower hUpper A hAne x p₀ hx₀ hp₀

end HodgeAtoms
