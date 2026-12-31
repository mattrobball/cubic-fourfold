module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_detect
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_stage_top_coefficient
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stage_algebra
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.stage_values
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers.stage_unit

public section

namespace HodgeAtoms

/-- The traces against complementary parameter powers recover all coefficients
visible at a finite Borel stage. The trace of the parameter's top power fixes
the normalization independently of the orientation convention. -/
theorem bigJFixed_polynomial_trace (s : ℕ)
    (tr : borelStageFamily PUnit.{1} s (2*s) →ₗ[ℂ] ℂ) (hinj : Function.Injective tr)
    (x : OrdinaryCohomologyRing (borelApproximation PUnit.{1} s) ℂ)
    (p : Polynomial ℂ) :
    let l := borelStageRestriction PUnit.{1} s (borelLambda PUnit ℂ)
    x = borelStageRestriction PUnit.{1} s (Polynomial.aeval (borelLambda PUnit ℂ) p) ↔
      ∀ i ≤ s, tr ((l ^ i * x) (2*s)) = p.coeff (s-i) * tr ((l ^ s) (2*s)) := by
  intro l
  obtain ⟨u, -, hu⟩ := borelStage_top_aeval s
  have hp (i : ℕ) : borelStageRestriction PUnit.{1} s (borelLambda PUnit ℂ ^ i) = l ^ i := by
    induction i with
    | zero =>
      rw [pow_zero, pow_zero, ← atStageMap_eq_borelStageRestriction, ← atStage_eq_atStageMap]
      exact borelStageRestriction_one PUnit.{1} s
    | succ i ih => rw [pow_succ, borelStageRestriction_mul, ih, pow_succ]
  have hu' : (l ^ s) (2*s) = u := by
    rw [← hp, borelStageRestriction_apply]
    simpa only [map_pow, Polynomial.aeval_X, Polynomial.coeff_X_pow_self, one_smul] using
      hu (Polynomial.X ^ s)
  have ht (i : ℕ) (hi : i ≤ s) :
      tr ((l ^ i * borelStageRestriction PUnit.{1} s
        (Polynomial.aeval (borelLambda PUnit ℂ) p)) (2*s)) =
        p.coeff (s-i) * tr ((l ^ s) (2*s)) := by
    rw [hu', ← hp, ← borelStageRestriction_mul, borelStageRestriction_apply]
    have h := hu (Polynomial.X ^ i * p)
    have hc := Polynomial.coeff_X_pow_mul p i (s-i)
    rw [Nat.sub_add_cancel hi] at hc
    rw [map_mul, map_pow, Polynomial.aeval_X, hc] at h
    rw [h, map_smul, smul_eq_mul]
  constructor
  · rintro rfl
    exact ht
  · intro h
    apply bigJFixed_point_detect
    intro i hi
    exact hinj ((h i hi).trans (ht i hi).symm)

end HodgeAtoms
