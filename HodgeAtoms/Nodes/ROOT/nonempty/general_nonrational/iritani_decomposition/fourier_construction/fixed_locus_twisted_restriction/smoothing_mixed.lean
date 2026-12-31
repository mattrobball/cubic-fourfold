module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_transition
import Mathlib.RingTheory.Regular.IsSMulRegular
import Mathlib.Tactic.LinearCombination

public section
namespace HodgeAtoms

/-- On overlap, the product of the linear parts of the two coordinates
has no pure squares and its mixed coefficient is the smoothing factor. -/
theorem bigJFixed_smoothing_mixed {R B : Type*} [CommRing R] [CommRing B]
    (x y a b c d r : R) (hx : IsSMulRegular R x)
    (hy : IsSMulRegular (R ⧸ Ideal.span {x}) y)
    (he : (a*x + b*y) * (c*x + d*y) = r * (x*y))
    (q : R →+* B) (qx : q x = 0) (qy : q y = 0) :
    q (a*c) = 0 ∧ q (b*d) = 0 ∧ q r = q (a*d+b*c) := by
  have cancel (z : R) (hz : x ∣ y*z) : x ∣ z :=
    Ideal.mem_span_singleton.mp ((isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mp hy z
      (Ideal.mem_span_singleton.mpr hz))
  obtain ⟨u,hu⟩ := cancel (b*d) (cancel (y*(b*d))
    ⟨r*y - a*(c*x+d*y) - b*y*c, by linear_combination he⟩)
  have h : a*c*x + (a*d + b*c - r + u*y)*y = 0 := by
    apply hx
    dsimp only
    rw [smul_zero, smul_eq_mul]
    linear_combination he - y^2 * hu
  obtain ⟨v,hv⟩ := cancel (a*d + b*c - r + u*y) ⟨-(a*c), by linear_combination h⟩
  have hac : a*c = -(v*y) := by
    apply hx
    dsimp only
    rw [smul_eq_mul, smul_eq_mul]
    linear_combination h - y * hv
  refine ⟨by rw [hac, map_neg, map_mul, qy, mul_zero, neg_zero],
    by rw [hu, map_mul, qx, zero_mul], ?_⟩
  rw [map_add, map_mul, map_mul]
  exact bigJFixed_smoothing_transition x y a b c d r hx hy he q qx qy

end HodgeAtoms
