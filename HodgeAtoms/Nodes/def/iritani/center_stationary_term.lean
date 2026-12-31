module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.center_stationary_index
public import HodgeAtoms.Nodes.Concepts.BernoulliStirlingStationaryExpansion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.lambda_phase
public import Mathlib.RingTheory.PowerSeries.Binomial
public import HodgeAtoms.Nodes.«def».formal_gaussian_stationary_moments
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public section
namespace HodgeAtoms
open scoped BigOperators
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
/-- One scalar stationary summand, without its input coefficient. All expansion
orders remain independent. The degree and moment tests impose the coefficient
of `t_Z^m` after the even contraction. -/
@[blueprint "center_stationary_term"]
noncomputable def centerStationaryTerm {R : Type*} [CommRing R] [Algebra ℂ R]
    (r : ℕ) (j : Fin (r - 1)) (z : Rˣ) (roots : Fin r → R)
    (m : ℤ) (i : CenterStationaryIndex r) : R := by
  classical
  let rat (a : ℚ) : R := algebraMap ℂ R (a : ℂ)
  let zi : R := ↑(z⁻¹ : Rˣ)
  let c : ℂ := 1 - (r : ℂ)
  let phaseDegree : ℕ := i.phase.sum fun k n => (k + 1) * n
  let phaseU : ℕ := i.phase.sum fun k n => (k + 3) * n
  let normalDegree : ℕ := (∑ a, (i.logarithm a).sum fun k n => (k + 1) * n) +
    (∑ a : Fin r, (i.binomial a + i.inverse a)) + (∑ a : Option (Fin r), i.stirling a)
  let degree : ℤ := 2 * (i.inputPower + normalDegree) + phaseDegree +
    i.substitution + i.jacobian + i.divisor
  let uDegree := phaseU + i.substitution + i.jacobian + i.divisor
  let phase : R := i.phase.prod fun k n =>
    (-(rat (((k + 2 : ℕ) : ℚ) / ((k + 3).factorial : ℚ))) * zi) ^ n *
      rat ((n.factorial : ℚ)⁻¹)
  let logs : R := ∏ a, (i.logarithm a).prod fun k n =>
    (-(roots a) * zi * (-roots a) ^ (k + 1) *
      rat ((-1 : ℚ) ^ (k + 2) / (((k + 1 : ℕ) : ℚ) * (k + 2 : ℕ)))) ^ n *
        rat ((n.factorial : ℚ)⁻¹)
  let halves : R := ∏ a,
    rat (PowerSeries.coeff (i.binomial a) (PowerSeries.binomialSeries ℚ (-1/2 : ℚ))) *
      (-roots a) ^ i.binomial a
  let bernoulli : R := ∏ a : Option (Fin r),
    rat (PowerSeries.coeff (i.stirling a) bernoulliStirlingStationaryExpansion) *
      (a.elim (z : R) (fun _ => -(z : R))) ^ i.stirling a
  let inverses : R := ∏ a,
    rat (PowerSeries.coeff (i.inverse a)
      (PowerSeries.binomialSeries ℚ (-(i.stirling (some a) : ℚ)))) *
        (-roots a) ^ i.inverse a
  let divisor := -(∑ a, roots a) * zi - rat (((r + 1 : ℕ) : ℚ) / 2)
  let scalar := algebraMap ℂ R (c ^ (i.inputPower + normalDegree)) * phase * logs *
    halves * bernoulli * inverses *
    rat ((-(i.inputPower + normalDegree) : ℤ) ^ i.substitution /
      (i.substitution.factorial : ℚ)) *
    rat ((i.jacobian.factorial : ℚ)⁻¹) *
    (divisor ^ i.divisor * rat ((i.divisor.factorial : ℚ)⁻¹)) *
    PowerSeries.coeff i.moment
      (formalGaussianStationaryMoments (PowerSeries.monomial uDegree (1 : R))) *
    (z : R) ^ i.moment *
    algebraMap ℂ R ((c * lambdaPhase r j) ^ (-m))
  exact if degree = 2 * m ∧ uDegree = 2 * i.moment then scalar else 0
end HodgeAtoms
