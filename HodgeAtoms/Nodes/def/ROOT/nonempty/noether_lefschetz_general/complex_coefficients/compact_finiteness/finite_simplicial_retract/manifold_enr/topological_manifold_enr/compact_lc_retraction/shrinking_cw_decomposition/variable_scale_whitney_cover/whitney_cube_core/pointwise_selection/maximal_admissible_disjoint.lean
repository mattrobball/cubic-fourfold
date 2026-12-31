module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.BoxIntegral.Box.Basic
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.compact_finiteness.finite_simplicial_retract.manifold_enr.topological_manifold_enr.compact_lc_retraction.shrinking_cw_decomposition.variable_scale_whitney_cover.whitney_cube_core.pointwise_selection.maximal_admissible_disjoint.dyadic_parent_overlap

public section

open Set Metric

namespace HodgeAtoms

/- Hatcher's dyadic cubes give a locally finite CW structure on the complement.  The
positive-dimensional cell sizes are comparable to their distance from the compact set,
and all cell diameters tend to zero near it. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_coefficients.compact_finiteness.finite_simplicial_retract.manifold_enr.topological_manifold_enr.compact_lc_retraction.shrinking_cw_decomposition.variable_scale_whitney_cover.whitney_cube_core.pointwise_selection.maximal_admissible_disjoint"]
theorem whitney_maximal_admissible_disjoint
    (n : ℕ) (hn : 0 < n)
    (B : (ℤ × (Fin n → ℤ)) → BoxIntegral.Box (Fin n))
    (hLower : ∀ p j, (B p).lower j = (p.2 j : ℝ) * (2 : ℝ) ^ p.1)
    (hUpper : ∀ p j, (B p).upper j = ((p.2 j : ℝ) + 1) * (2 : ℝ) ^ p.1)
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    let D : (ℤ × (Fin n → ℤ)) → Set (EuclideanSpace ℝ (Fin n)) := fun p => WithLp.ofLp ⁻¹' BoxIntegral.Box.Icc (B p)
    let parent : (ℤ × (Fin n → ℤ)) → (ℤ × (Fin n → ℤ)) := fun p => (p.1 + 1, fun j => p.2 j / 2)
    let admissible : (ℤ × (Fin n → ℤ)) → Prop := fun p => ∀ y ∈ D p, ∀ a : A, Metric.diam (D p) ≤ dist y a.1
    ∀ p q, p ≠ q → admissible p → ¬ admissible (parent p) →
      admissible q → ¬ admissible (parent q) →
      Disjoint (interior (D p)) (interior (D q)) := by
  classical
  intro D parent admissible p q hp hpd hq hqd hqnd
  by_contra hdisj
  have hne : (interior (D p) ∩ interior (D q)).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hempty
    exact hdisj (Set.disjoint_iff_inter_eq_empty.mpr hempty)
  have hbounded (r : ℤ × (Fin n → ℤ)) : Bornology.IsBounded (D r) :=
    (PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).isClosedEmbedding.isCompact_preimage
      (B r).isCompact_Icc |>.isBounded
  rcases HodgeAtoms.whitney_dyadic_parent_overlap n hn B hLower hUpper p q hp hne with hsub | hsub
  · apply hq
    intro y hy a
    exact (Metric.diam_mono hsub (hbounded q)).trans (hqd y (hsub hy) a)
  · apply hqnd
    intro y hy a
    exact (Metric.diam_mono hsub (hbounded p)).trans (hpd y (hsub hy) a)

end HodgeAtoms
