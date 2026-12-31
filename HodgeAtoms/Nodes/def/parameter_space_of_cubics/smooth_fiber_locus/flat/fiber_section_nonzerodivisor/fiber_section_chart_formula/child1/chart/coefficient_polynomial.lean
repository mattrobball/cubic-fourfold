module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic

@[expose] public section

/-- For finitely many variables, any prescribed coefficients of a fixed total degree are the
coefficients of a homogeneous polynomial of that degree. -/
@[blueprint "def.parameter_space_of_cubics.smooth_fiber_locus.flat.fiber_section_nonzerodivisor.fiber_section_chart_formula.child1.chart.coefficient_polynomial"]
lemma coefficientPolynomial (K : Type) [Field K] {σ : Type} [Fintype σ] (n : ℕ)
    (a : (σ →₀ ℕ) → K) :
    ∃ F : MvPolynomial σ K,
      F ∈ MvPolynomial.homogeneousSubmodule σ K n ∧
      ∀ d : σ →₀ ℕ, d.degree = n → (MvPolynomial.lcoeff K d) F = a d := by
  classical
  let s := (Finsupp.finite_of_degree_eq (σ := σ) n).toFinset
  refine ⟨∑ d ∈ s, MvPolynomial.monomial d (a d), ?_, ?_⟩
  · apply Submodule.sum_mem
    intro d hd
    exact MvPolynomial.isHomogeneous_monomial (a d) (by simpa [s] using hd)
  · intro d hd
    have hds : d ∈ s := by simpa [s] using hd
    simp [MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial, hds]
