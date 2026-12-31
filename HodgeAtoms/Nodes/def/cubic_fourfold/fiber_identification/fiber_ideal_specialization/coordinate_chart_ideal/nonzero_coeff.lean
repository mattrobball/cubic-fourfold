module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section

/-- A nonzero homogeneous multivariate polynomial has a nonzero coefficient in its degree. -/
@[blueprint "def.cubic_fourfold.fiber_identification.fiber_ideal_specialization.coordinate_chart_ideal.nonzero_coeff"]
theorem cubicFiber_nonzero_coeff
    {σ R : Type*} [CommSemiring R] {n : ℕ}
    (F : MvPolynomial σ R) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule σ R n) :
    ∃ k : { d : σ →₀ ℕ // d.degree = n }, F.coeff k.1 ≠ 0 := by
  by_contra h
  push Not at h
  apply hF
  have hhom' : F.IsHomogeneous n := (MvPolynomial.mem_homogeneousSubmodule n F).mp hhom
  apply MvPolynomial.ext
  intro d
  by_cases hd : d.degree = n
  · simpa using h ⟨d, hd⟩
  · simpa using MvPolynomial.IsHomogeneous.coeff_eq_zero hhom' (d := d) hd

end
