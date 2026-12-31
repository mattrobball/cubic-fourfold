module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.Regular.SMul
import Mathlib.Tactic.LinearCombination

public section
namespace HodgeAtoms

/-- On any common étale refinement of two smoothing charts, the transition
factor of the parameter is the mixed coefficient of the product of the two
linear forms on the node. This also permits interchange of the branches. -/
theorem bigJFixed_smoothing_transition {R B : Type*} [CommRing R] [CommRing B]
    (x y a b c d r : R) (hx : IsSMulRegular R x)
    (hy : IsSMulRegular (R ⧸ Ideal.span {x}) y)
    (he : (a*x + b*y) * (c*x + d*y) = r * (x*y))
    (q : R →+* B) (qx : q x = 0) (qy : q y = 0) :
    q r = q a * q d + q b * q c := by
  let I : Ideal R := Ideal.span {x}
  let f := Ideal.Quotient.mk I
  have fx : f x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have cancel (z : R) (hz : f (y*z) = 0) : f z = 0 := by
    apply hy
    dsimp only
    rw [smul_zero]
    exact hz
  have hbd : f (b*d) = 0 := by
    apply cancel
    apply cancel
    have h := congrArg f he
    simp only [map_add, map_mul, fx, mul_zero, zero_add, zero_mul] at h
    rw [show y*(y*(b*d)) = b*y*(d*y) by ring]
    simpa only [map_mul] using h
  obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hbd :
    b*d ∈ Ideal.span {x})
  have h : a*c*x + (a*d + b*c - r + u*y)*y = 0 := by
    apply hx
    dsimp only
    rw [smul_zero, smul_eq_mul]
    linear_combination he - y^2 * hu
  have h' : f (a*d + b*c - r + u*y) = 0 := by
    apply cancel
    rw [mul_comm, show (a*d + b*c - r + u*y)*y = -(a*c*x) by linear_combination h]
    rw [map_neg, map_mul, fx, mul_zero, neg_zero]
  obtain ⟨v,hv⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h' :
    a*d + b*c - r + u*y ∈ Ideal.span {x})
  have hq := congrArg q hv
  simp only [map_add, map_sub, map_mul, qx, qy, mul_zero, zero_mul, add_zero] at hq
  exact (sub_eq_zero.mp hq).symm

end HodgeAtoms
