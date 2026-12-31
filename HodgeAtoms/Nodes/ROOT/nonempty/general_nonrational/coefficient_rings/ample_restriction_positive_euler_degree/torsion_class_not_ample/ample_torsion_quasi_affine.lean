module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.affine_section_basis_gives_immersion.section_trivialization


@[expose] public section

open AlgebraicGeometry

namespace HodgeAtoms

/-- An ample line-bundle class with a trivial positive power makes the scheme quasi-affine. -/
@[blueprint "ample_torsion_quasi_affine"]
theorem ample_torsion_quasi_affine
    (X : AlgebraicGeometry.Scheme) (a : TauCeti.AlgebraicGeometry.LineBundleClass X)
    (n : ℕ) (hn : 0 < n) (ha : a.IsAmple) (h : a ^ n = 1) : X.IsQuasiAffine := by
  have h_unit : (1 : TauCeti.AlgebraicGeometry.LineBundleClass X).IsAmple := by
    refine ⟨ha.compactSpace, ?_⟩
    intro x
    obtain ⟨m, hm, K, hK, s, hx, hs⟩ := ha.exists_isAffineOpen_nonvanishingLocus x
    obtain ⟨K', s', hK', hl⟩ :=
      HodgeAtoms.exists_tensorPower_section_same_locus K s n (Nat.succ_le_iff.mpr hn)
    have hclass : (TauCeti.AlgebraicGeometry.LineBundleClass.mk K) ^ n = 1 := by
      calc
        _ = (a ^ m) ^ n := by rw [hK]
        _ = a ^ (m * n) := (pow_mul a m n).symm
        _ = a ^ (n * m) := by rw [Nat.mul_comm m n]
        _ = (a ^ n) ^ m := pow_mul a n m
        _ = 1 := by simp [h]
    have hKone : TauCeti.AlgebraicGeometry.LineBundleClass.mk K' = 1 := hK'.trans hclass
    refine ⟨1, Nat.zero_lt_one, K', ?_, s', ?_, ?_⟩
    · simp [hKone]
    · rw [hl]
      exact hx
    · rw [hl]
      exact hs
  exact (TauCeti.AlgebraicGeometry.LineBundleClass.isAmple_one_iff).mp h_unit

end HodgeAtoms
