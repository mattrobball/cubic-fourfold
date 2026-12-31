module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv
public import Mathlib.Algebra.Polynomial.Basic
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring
public import Mathlib.Algebra.Homology.HomotopyCategory.Shift
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Mathlib.RingTheory.MvPolynomial
public import Mathlib.RingTheory.Smooth.StandardSmooth

@[expose] public section

namespace HodgeAtoms

/-- Primary and positive-loop coefficients in a Fourier chart, written on the
ambient lattice by zero extension. The powers of z belong only to the regular
factor. Coefficients are in the full graded cohomology of the target. -/
@[blueprint "fourier_chart_factors"]
structure FourierChartFactors (F L J : Type) [TopologicalSpace F]
    (cone : Set L) (weight : L → ℤ) (bulkWeight : J → ℤ) where
  primary : L → (J →₀ ℕ) → OrdinaryCohomologyRing F ℂ
  regular : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing F ℂ)
  support : ∀ d m, d ∉ cone ∨ (∃ a, Odd (bulkWeight a) ∧ 1 < m a) →
    primary d m = 0 ∧ regular d m = 0
  primary_degree : ∀ d m n, (primary d m) n ≠ 0 →
    (n : ℤ) + weight d + m.sum (fun a e => (e : ℤ) * bulkWeight a) = 2
  regular_degree : ∀ d m k n, ((regular d m).coeff k) n ≠ 0 →
    (n : ℤ) + 2 * (k : ℤ) + weight d + m.sum (fun a e => (e : ℤ) * bulkWeight a) = 0

end HodgeAtoms
