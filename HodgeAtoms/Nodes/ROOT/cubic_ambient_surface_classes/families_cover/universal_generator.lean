module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TauCeti.RingTheory.MvPolynomial.Finrank

public section

open MvPolynomial TauCeti

namespace HodgeAtoms

/-- The universal homogeneous polynomial for slot `j` in a degree profile. The coefficient
variables are indexed by a slot and a monomial of its prescribed degree. -/
@[blueprint "projective_universal_homogeneous_generator"]
noncomputable def universalHomogeneousGenerator {σ ι : Type} [Finite σ]
    (R : Type) [CommRing R] (degrees : ι → ℕ) (j : ι) :
    homogeneousSubmodule σ
      (MvPolynomial (Σ i, {m : σ →₀ ℕ // m.degree = degrees i}) R) (degrees j) := by
  classical
  letI := (Finsupp.finite_of_degree_eq (σ := σ) (degrees j)).fintype
  exact ⟨∑ m : {m : σ →₀ ℕ // m.degree = degrees j}, monomial m.1 (X ⟨j, m⟩),
    IsHomogeneous.sum _ _ _ fun m _ => isHomogeneous_monomial _ m.2⟩

/-- The polynomial underlying the universal generator is its coefficient expansion. -/
theorem universalHomogeneousGenerator_val {σ ι : Type} [Finite σ]
    (R : Type) [CommRing R] (d : ι → ℕ) (j : ι) :
    letI := (Finsupp.finite_of_degree_eq (σ := σ) (d j)).fintype
    (universalHomogeneousGenerator (σ := σ) R d j).1 =
      ∑ m : {m : σ →₀ ℕ // m.degree = d j}, monomial m.1 (X ⟨j, m⟩) := by
  rfl

/-- Evaluating the coefficient variables at the coefficients of forms gives those forms. -/
theorem universalHomogeneousGenerator_map_eval {σ ι : Type} [Finite σ]
    {R : Type} [CommRing R] (d : ι → ℕ) (g : ∀ j, homogeneousSubmodule σ R (d j)) (j : ι) :
    map (eval fun v => (g v.1).1.coeff v.2.1)
      (universalHomogeneousGenerator (σ := σ) R d j).1 = (g j).1 := by
  letI := (Finsupp.finite_of_degree_eq (σ := σ) (d j)).fintype
  rw [universalHomogeneousGenerator_val]
  simp only [map_sum, map_monomial, eval_X]
  have h := congrArg (homogeneousSubmodule σ R (d j)).subtype
    ((homogeneousMonomialBasis (d j)).sum_repr (g j))
  simpa only [map_sum, map_smul, Submodule.subtype_apply, homogeneousMonomialBasis_repr_apply,
    coe_homogeneousMonomialBasis, smul_monomial, smul_eq_mul, mul_one] using h

end HodgeAtoms
