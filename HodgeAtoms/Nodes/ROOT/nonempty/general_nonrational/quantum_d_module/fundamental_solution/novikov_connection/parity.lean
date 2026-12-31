module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.BorelCohomologyRing
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.lambda_power
import Mathlib.Algebra.Polynomial.AlgebraMap

public section
namespace HodgeAtoms

/-- A polynomial in the degree-two equivariant parameter preserves parity. -/
theorem borelPolynomial_parity (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (p : Polynomial ℂ) (k : ℕ)
    (x : borelCohomology (ModuleCat.of ℂ ℂ) Y k) (j : ℕ) :
    (Polynomial.aeval (borelLambda Y ℂ) p * DirectSum.of
      (fun n => (borelCohomology (ModuleCat.of ℂ ℂ) Y n : Type)) k x) j ≠ 0 →
      (Odd j ↔ Odd k) := by
  intro h
  by_contra hne
  apply h
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_mul, DFinsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun r _ => ?_
  obtain ⟨c, hc⟩ := borelLambda_pow_eq_of Y r
  have hj : j ≠ 2 * r + k := by
    simp only [Nat.odd_iff] at hne
    omega
  rw [smul_mul_assoc, DFinsupp.smul_apply, hc, DirectSum.of_mul_of,
    DirectSum.of_eq_of_ne _ _ _ hj, smul_zero]

end HodgeAtoms
