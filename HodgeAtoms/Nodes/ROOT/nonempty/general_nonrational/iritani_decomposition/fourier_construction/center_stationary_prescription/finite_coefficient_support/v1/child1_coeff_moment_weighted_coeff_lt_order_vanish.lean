module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.center_stationary_term
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.lambda_phase
import HodgeAtoms.Nodes.«def».iritani.center_stationary_term.api
public import Mathlib.RingTheory.LaurentSeries
public section
open scoped BigOperators
namespace HodgeAtoms
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

/-- Below the order monomial, every stationary summand times the input coefficient vanishes. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.center_stationary_prescription.finite_coefficient_support.v1.child1_coeff_moment.weighted_coeff.lt_order_vanish"]
theorem centerStationaryWeightedFinsum_eq_zero_of_lt_order {R : Type*} [CommRing R]
    [Algebra ℂ R] [Algebra ℚ R] [IsScalarTower ℚ ℂ R] (r : ℕ) (j : Fin (r - 1))
    (z : Rˣ) (roots : Fin r → R) (g : LaurentSeries R) (m : ℤ)
    (hlt : 2 * m < 2 * g.order) :
    (∑ᶠ i : CenterStationaryIndex r,
        centerStationaryTerm r j z roots m i *
          algebraMap ℂ R (((1 - (r : ℂ)) * lambdaPhase r j) ^ m) *
          g.coeff i.inputPower) = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun i => ?_
  by_cases hcoeff : g.coeff i.inputPower = 0
  · simp [hcoeff]
  · have hge : g.order ≤ i.inputPower := le_of_not_gt fun hlt' =>
      hcoeff (HahnSeries.coeff_eq_zero_of_lt_order hlt')
    by_cases hterm0 : centerStationaryTerm r j z roots m i = 0
    · simp [hterm0]
    · have hdeg :
          2 * (i.inputPower + (((∑ a, (i.logarithm a).sum fun k n => (k + 1) * n) +
            (∑ a : Fin r, (i.binomial a + i.inverse a)) +
            (∑ a : Option (Fin r), i.stirling a) : ℕ) : ℤ)) +
            ((i.phase.sum fun k n => (k + 1) * n : ℕ) : ℤ) +
            i.substitution + i.jacobian + i.divisor = 2 * m ∧
          (i.phase.sum fun k n => (k + 3) * n) + i.substitution + i.jacobian +
            i.divisor = 2 * i.moment := by
        have hi : centerStationaryTerm r j z roots m i ≠ 0 := hterm0
        rw [centerStationaryTerm_def] at hi
        dsimp only at hi
        split at hi
        · assumption
        · exact (hi rfl).elim
      have hge2 : (2 * g.order : ℤ) ≤ 2 * m := by
        have hnd :
            (0 : ℤ) ≤
              (((∑ a, (i.logarithm a).sum fun k n => (k + 1) * n) +
                (∑ a : Fin r, (i.binomial a + i.inverse a)) +
                (∑ a : Option (Fin r), i.stirling a) : ℕ) : ℤ) :=
          Int.natCast_nonneg _
        have hrest :
            (0 : ℤ) ≤ ((i.phase.sum fun k n => (k + 1) * n : ℕ) : ℤ) +
              i.substitution + i.jacobian + i.divisor :=
          add_nonneg (add_nonneg (add_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
            (Int.natCast_nonneg _)) (Int.natCast_nonneg _)
        have hsum : g.order ≤ i.inputPower +
            (((∑ a, (i.logarithm a).sum fun k n => (k + 1) * n) +
              (∑ a : Fin r, (i.binomial a + i.inverse a)) +
              (∑ a : Option (Fin r), i.stirling a) : ℕ) : ℤ) :=
          le_trans hge (le_add_of_nonneg_right hnd)
        have : (2 * g.order : ℤ) ≤
            2 * (i.inputPower + (((∑ a, (i.logarithm a).sum fun k n => (k + 1) * n) +
              (∑ a : Fin r, (i.binomial a + i.inverse a)) +
              (∑ a : Option (Fin r), i.stirling a) : ℕ) : ℤ)) :=
          mul_le_mul_of_nonneg_left hsum (by norm_num)
        calc (2 * g.order : ℤ)
            ≤ 2 * (i.inputPower + (((∑ a, (i.logarithm a).sum fun k n => (k + 1) * n) +
                (∑ a : Fin r, (i.binomial a + i.inverse a)) +
                (∑ a : Option (Fin r), i.stirling a) : ℕ) : ℤ)) := this
          _ ≤ 2 * (i.inputPower + (((∑ a, (i.logarithm a).sum fun k n => (k + 1) * n) +
                (∑ a : Fin r, (i.binomial a + i.inverse a)) +
                (∑ a : Option (Fin r), i.stirling a) : ℕ) : ℤ)) +
                ((i.phase.sum fun k n => (k + 1) * n : ℕ) : ℤ) +
                i.substitution + i.jacobian + i.divisor := by linarith [hrest]
          _ = 2 * m := hdeg.1
      exact absurd hge2 (not_le.mpr hlt)
end HodgeAtoms
