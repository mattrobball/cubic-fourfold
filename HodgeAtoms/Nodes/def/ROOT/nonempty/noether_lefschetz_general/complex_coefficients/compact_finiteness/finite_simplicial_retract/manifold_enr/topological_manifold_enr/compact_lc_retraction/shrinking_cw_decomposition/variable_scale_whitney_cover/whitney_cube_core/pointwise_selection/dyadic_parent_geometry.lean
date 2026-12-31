module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Homotopy.LocallyContractible
public import Mathlib.Topology.CWComplex.Classical.Subcomplex
public import Mathlib.Analysis.BoxIntegral.Box.Basic

public section

open Set Metric Filter

namespace HodgeAtoms

@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_coefficients.compact_finiteness.finite_simplicial_retract.manifold_enr.topological_manifold_enr.compact_lc_retraction.shrinking_cw_decomposition.variable_scale_whitney_cover.whitney_cube_core.pointwise_selection.dyadic_parent_geometry.parent_diameter_scaling"]
theorem whitney_dyadic_parent_diameter_scaling
    (n : ℕ) (hn : 0 < n)
    (B : (ℤ × (Fin n → ℤ)) → BoxIntegral.Box (Fin n))
    (hLower : ∀ p j, (B p).lower j = (p.2 j : ℝ) * (2 : ℝ) ^ p.1)
    (hUpper : ∀ p j, (B p).upper j = ((p.2 j : ℝ) + 1) * (2 : ℝ) ^ p.1) :
    let D : (ℤ × (Fin n → ℤ)) → Set (EuclideanSpace ℝ (Fin n)) := fun p => WithLp.ofLp ⁻¹' BoxIntegral.Box.Icc (B p)
    let parent : (ℤ × (Fin n → ℤ)) → (ℤ × (Fin n → ℤ)) := fun p => (p.1 + 1, fun j => p.2 j / 2)
    ∀ p, Metric.diam (D (parent p)) = 2 * Metric.diam (D p) := by
  intro D parent p
  have hpositive : 0 < n := hn
  have hpow (k : ℤ) : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    ring
  have hdiam (q : ℤ × (Fin n → ℤ)) :
      Metric.diam (D q) = dist (WithLp.toLp 2 (B q).upper) (WithLp.toLp 2 (B q).lower) := by
    have hcompact : IsCompact (D q) :=
      (PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).isClosedEmbedding.isCompact_preimage
        (B q).isCompact_Icc
    apply le_antisymm
    · apply Metric.diam_le_of_forall_dist_le dist_nonneg
      intro x hx y hy
      change WithLp.ofLp x ∈ Set.Icc (B q).lower (B q).upper at hx
      change WithLp.ofLp y ∈ Set.Icc (B q).lower (B q).upper at hy
      rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
      apply Real.sqrt_le_sqrt
      apply Finset.sum_le_sum
      intro j hj
      have hxj : WithLp.ofLp x j ∈ Set.Icc ((B q).lower j) ((B q).upper j) :=
        ⟨hx.1 j, hx.2 j⟩
      have hyj : WithLp.ofLp y j ∈ Set.Icc ((B q).lower j) ((B q).upper j) :=
        ⟨hy.1 j, hy.2 j⟩
      have hcoord := Real.dist_le_of_mem_Icc hxj hyj
      have hspan : (B q).upper j - (B q).lower j =
          dist ((WithLp.toLp 2 (B q).upper).ofLp j)
            ((WithLp.toLp 2 (B q).lower).ofLp j) := by
        simp only [Real.dist_eq]
        rw [abs_of_nonneg (sub_nonneg.mpr ((B q).lower_le_upper j))]
      rw [Real.dist_eq] at hcoord
      have hcoord2 : dist (x.ofLp j) (y.ofLp j) ≤
          dist ((WithLp.toLp 2 (B q).upper).ofLp j)
            ((WithLp.toLp 2 (B q).lower).ofLp j) := by
        calc
          _ = |x.ofLp j - y.ofLp j| := Real.dist_eq _ _
          _ ≤ (B q).upper j - (B q).lower j := hcoord
          _ = _ := hspan
      gcongr
    · apply Metric.dist_le_diam_of_mem hcompact.isBounded
      · change WithLp.ofLp (WithLp.toLp 2 _) ∈ BoxIntegral.Box.Icc (B q)
        simp only [BoxIntegral.Box.upper_mem_Icc]
      · change WithLp.ofLp (WithLp.toLp 2 _) ∈ BoxIntegral.Box.Icc (B q)
        simp only [BoxIntegral.Box.lower_mem_Icc]
  have hside :
      (B (parent p)).upper - (B (parent p)).lower =
        (2 : ℝ) • ((B p).upper - (B p).lower) := by
    ext j
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    dsimp [parent]
    rw [hUpper, hLower, hUpper, hLower, hpow]
    ring
  rw [hdiam (parent p), hdiam p, EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  have hside' := congrArg (fun v : Fin n → ℝ => ∑ j, v j ^ 2) hside
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow] at hside'
  have hsideSum :
      (∑ i, ((B (parent p)).upper i - (B (parent p)).lower i) ^ 2) =
        4 * (∑ i, ((B p).upper i - (B p).lower i) ^ 2) := by
    calc
      _ = ∑ i, 2 ^ 2 * ((B p).upper - (B p).lower) i ^ 2 := hside'
      _ = 4 * (∑ i, ((B p).upper i - (B p).lower i) ^ 2) := by
        rw [show (2 : ℝ) ^ 2 = 4 by norm_num, ← Finset.mul_sum]
        rfl
  have hdist (q : ℤ × (Fin n → ℤ)) :
      (∑ i, dist ((B q).upper i) ((B q).lower i) ^ 2) =
        ∑ i, ((B q).upper i - (B q).lower i) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ((B q).lower_le_upper i))]
  rw [hdist (parent p), hdist p, hsideSum]
  calc
    Real.sqrt (4 * (∑ i, ((B p).upper i - (B p).lower i) ^ 2)) =
        Real.sqrt 4 * Real.sqrt (∑ i, ((B p).upper i - (B p).lower i) ^ 2) := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    _ = 2 * Real.sqrt (∑ i, ((B p).upper i - (B p).lower i) ^ 2) := by
      have hsqrt : Real.sqrt (4 : ℝ) = 2 :=
        (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
      rw [hsqrt]

/- Hatcher's dyadic cubes give a locally finite CW structure on the complement.  The
positive-dimensional cell sizes are comparable to their distance from the compact set,
and all cell diameters tend to zero near it. -/

@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_coefficients.compact_finiteness.finite_simplicial_retract.manifold_enr.topological_manifold_enr.compact_lc_retraction.shrinking_cw_decomposition.variable_scale_whitney_cover.whitney_cube_core.pointwise_selection.dyadic_parent_geometry"]
theorem whitney_dyadic_parent_geometry
    (n : ℕ) (hn : 0 < n)
    (B : (ℤ × (Fin n → ℤ)) → BoxIntegral.Box (Fin n))
    (hLower : ∀ p j, (B p).lower j = (p.2 j : ℝ) * (2 : ℝ) ^ p.1)
    (hUpper : ∀ p j, (B p).upper j = ((p.2 j : ℝ) + 1) * (2 : ℝ) ^ p.1) :
    let D : (ℤ × (Fin n → ℤ)) → Set (EuclideanSpace ℝ (Fin n)) := fun p => WithLp.ofLp ⁻¹' BoxIntegral.Box.Icc (B p)
    let parent : (ℤ × (Fin n → ℤ)) → (ℤ × (Fin n → ℤ)) := fun p => (p.1 + 1, fun j => p.2 j / 2)
    ∀ p, 0 < Metric.diam (D p) ∧ D p ⊆ D (parent p) ∧
      Metric.diam (D (parent p)) = 2 * Metric.diam (D p) := by
  classical
  intro D parent p
  have hpow (k : ℤ) : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    ring
  have hbox (q : ℤ × (Fin n → ℤ)) : IsCompact (D q) :=
    (PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).isClosedEmbedding.isCompact_preimage
      (B q).isCompact_Icc
  have hscale (q : ℤ × (Fin n → ℤ)) : 0 < (2 : ℝ) ^ q.1 :=
    zpow_pos (by norm_num) _
  have hnontriv (q : ℤ × (Fin n → ℤ)) : (D q).Nontrivial := by
    let j : Fin n := ⟨0, hn⟩
    let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (B q).lower
    let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (B q).upper
    have hx : x ∈ D q := by
      change WithLp.ofLp x ∈ BoxIntegral.Box.Icc (B q)
      simp [x]
    have hy : y ∈ D q := by
      change WithLp.ofLp y ∈ BoxIntegral.Box.Icc (B q)
      simp [y]
    have hxy : x ≠ y := by
      intro h
      have h' := congrArg (fun z : EuclideanSpace ℝ (Fin n) => WithLp.ofLp z) h
      have hcoord := congrFun h' j
      simp only [x, y] at hcoord
      have hl := hLower q j
      have hu := hUpper q j
      rw [hl, hu] at hcoord
      have hp := hscale q.1
      have hlt : (q.2 j : ℝ) * (2 : ℝ) ^ q.1 <
          ((q.2 j : ℝ) + 1) * (2 : ℝ) ^ q.1 :=
        mul_lt_mul_of_pos_right (by norm_num) hp
      exact (ne_of_lt hlt) hcoord
    exact ⟨x, hx, y, hy, hxy⟩
  have hdiampos (q : ℤ × (Fin n → ℤ)) : 0 < Metric.diam (D q) :=
    Metric.diam_pos (hnontriv q) (hbox q).isBounded
  have hsubset : D p ⊆ D (parent p) := by
    intro x hx
    change (B p).lower ≤ WithLp.ofLp x ∧ WithLp.ofLp x ≤ (B p).upper at hx
    change (B (parent p)).lower ≤ WithLp.ofLp x ∧ WithLp.ofLp x ≤ (B (parent p)).upper
    dsimp [parent]
    constructor
    · intro j
      have hq : 2 * (p.2 j / 2) ≤ p.2 j := by omega
      have hqR : 2 * ((p.2 j / 2 : ℤ) : ℝ) ≤ (p.2 j : ℝ) := by exact_mod_cast hq
      have hs := hscale p.1
      have hxL := hx.1 j
      rw [hLower p j] at hxL
      rw [hLower, hpow]
      calc
        ((p.2 j / 2 : ℤ) : ℝ) * (2 * (2 : ℝ) ^ p.1) =
            (2 * ((p.2 j / 2 : ℤ) : ℝ)) * (2 : ℝ) ^ p.1 := by ring
        _ ≤ (p.2 j : ℝ) * (2 : ℝ) ^ p.1 := mul_le_mul_of_nonneg_right hqR hs.le
        _ ≤ WithLp.ofLp x j := hxL
    · intro j
      have hq : p.2 j + 1 ≤ 2 * (p.2 j / 2) + 2 := by omega
      have hqR : (p.2 j : ℝ) + 1 ≤
          2 * ((p.2 j / 2 : ℤ) : ℝ) + 2 := by exact_mod_cast hq
      have hs := hscale p.1
      have hxU := hx.2 j
      rw [hUpper p j] at hxU
      rw [hUpper, hpow]
      calc
        (((p.2 j / 2 : ℤ) : ℝ) + 1) * (2 * (2 : ℝ) ^ p.1) =
            (2 * ((p.2 j / 2 : ℤ) : ℝ) + 2) * (2 : ℝ) ^ p.1 := by ring
        _ ≥ ((p.2 j : ℝ) + 1) * (2 : ℝ) ^ p.1 :=
          mul_le_mul_of_nonneg_right hqR hs.le
        _ ≥ WithLp.ofLp x j := hxU
  have hscaling : ∀ q, Metric.diam (D (parent q)) = 2 * Metric.diam (D q) :=
    whitney_dyadic_parent_diameter_scaling n hn B hLower hUpper
  exact ⟨hdiampos p, hsubset, hscaling p⟩
end HodgeAtoms
