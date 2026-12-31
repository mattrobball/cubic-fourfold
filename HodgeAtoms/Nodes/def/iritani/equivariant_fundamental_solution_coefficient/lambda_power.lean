module

public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers.api
import HodgeAtoms.Nodes.«def».iritani.borel_lambda_injective
import Mathlib.Algebra.Polynomial.AlgebraMap

public section

namespace HodgeAtoms

/-- The unit of the Borel cohomology ring of a point is not zero. -/
theorem borelCohomologyRing_punit_one_ne_zero : (1 : BorelCohomologyRing PUnit.{1} ℂ) ≠ 0 := by
  intro h
  have h0 : (borelApproximation PUnit.{1} 0).singularCohomologyZeroOne (k := ℂ) = 0 := by
    rw [← borelCohomologyGRing_one ℂ PUnit.{1}]
    have h1 := DFunLike.congr_fun h 0
    rw [DirectSum.one_def, DirectSum.of_eq_same, DirectSum.zero_apply] at h1
    exact h1
  let v : Units.nonZeroSubMul ℂ (Fin (0 + 1) → ℂ) :=
    ⟨fun _ => 1, fun h => one_ne_zero (congrFun h 0)⟩
  let x : borelApproximation PUnit.{1} 0 := Quotient.mk _ (v, PUnit.unit)
  have h2 := TauCeti.singularCohomologyZeroEval_singularCohomologyZeroOne (k := ℂ) x
  rw [h0, map_zero] at h2
  exact zero_ne_one h2

/-- No power of the equivariant parameter of a point is zero. -/
theorem borelLambda_punit_pow_ne_zero (r : ℕ) : (borelLambda PUnit.{1} ℂ) ^ r ≠ 0 := by
  induction r with
  | zero => rw [pow_zero]; exact borelCohomologyRing_punit_one_ne_zero
  | succ k ih =>
    intro h
    refine ih (borelLambdaNeg_mul_injective PUnit.{1} (fun _ _ => rfl) ?_)
    change -borelLambda PUnit.{1} ℂ * borelLambda PUnit.{1} ℂ ^ k = -borelLambda PUnit.{1} ℂ * 0
    rw [mul_zero, neg_mul, ← pow_succ', h, neg_zero]

/-- The `r`-th power of the equivariant parameter is pure of degree `2 r`. -/
theorem borelLambda_pow_eq_of (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (r : ℕ) :
    ∃ x : (borelCohomology (ModuleCat.of ℂ ℂ) Y (2 * r) : Type), borelLambda Y ℂ ^ r =
      DirectSum.of (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) (2 * r) x := by
  induction r with
  | zero => exact ⟨_, (pow_zero (borelLambda Y ℂ)).trans (DirectSum.one_def _)⟩
  | succ k ih =>
    obtain ⟨x, hx⟩ := ih
    obtain ⟨c, hc⟩ := borelLambda_degree_two Y ℂ
    rw [pow_succ, hx, hc, DirectSum.of_mul_of]
    exact ⟨_, rfl⟩

/-- The component of degree `2 r` of a polynomial in the equivariant parameter of a point is not
zero when its `r`-th coefficient is not zero. -/
theorem aeval_borelLambda_punit_component_ne_zero (p : Polynomial ℂ) (r : ℕ)
    (hr : p.coeff r ≠ 0) :
    (Polynomial.aeval (borelLambda PUnit.{1} ℂ) p) (2 * r) ≠ 0 := by
  classical
  have hoff : ∀ r', r' ≠ r → ((borelLambda PUnit.{1} ℂ) ^ r') (2 * r) = 0 := by
    intro r' h
    obtain ⟨x, hx⟩ := borelLambda_pow_eq_of PUnit.{1} r'
    rw [hx, DirectSum.of_eq_of_ne _ _ _ (by omega)]
  have hon : ((borelLambda PUnit.{1} ℂ) ^ r) (2 * r) ≠ 0 := by
    intro h
    obtain ⟨x, hx⟩ := borelLambda_pow_eq_of PUnit.{1} r
    rw [hx, DirectSum.of_eq_same] at h
    exact borelLambda_punit_pow_ne_zero r (by rw [hx, h, map_zero])
  have hsum : (Polynomial.aeval (borelLambda PUnit.{1} ℂ) p) (2 * r) =
      p.coeff r • ((borelLambda PUnit.{1} ℂ) ^ r) (2 * r) := by
    rw [Polynomial.aeval_eq_sum_range, DirectSum.sum_apply]
    refine (Finset.sum_eq_single r (fun r' _ h => ?_) fun h => ?_).trans ?_
    · rw [DirectSum.smul_apply, hoff r' h, smul_zero]
    · exact absurd (Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero hr))) h
    · rw [DirectSum.smul_apply]
  rw [hsum]
  exact smul_ne_zero hr hon

end HodgeAtoms
