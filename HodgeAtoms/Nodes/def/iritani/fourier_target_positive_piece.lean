module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Span.Basic
public import HodgeAtoms.Nodes.def.iritani.borel_trivial_action_localized_equiv
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring
public import Mathlib.Algebra.Homology.HomotopyCategory.Shift
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Mathlib.RingTheory.MvPolynomial
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import Mathlib.Topology.Compactness.Paracompact
public import TauCeti.Topology.Algebra.ProperAction.Basic

public noncomputable section

namespace HodgeAtoms

/-- Weight-w part of the ordinary positive loop module. Lattice elements
are written (l,k); in a chamber k is zero and on a Laurent target it is the
exponent of the ramified parameter. Its pole order is bounded at each
fixed numerical degree and bulk monomial, uniformly in the z-modes. -/
@[blueprint "fourier_target_positive_piece"]
def fourierTargetPositivePiece (F L J : Type) [TopologicalSpace F]
    (allowed : L × ℤ → Prop) (weight : L × ℤ → ℤ) (bulk : J → ℤ) (w : ℤ) :
    Submodule ℂ ((L × ℤ) → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing F ℂ)) :=
  Submodule.span ℂ {v |
    (∀ l m, (¬ allowed l ∨ ∃ j, Odd (bulk j) ∧ 1 < m j) → v l m = 0) ∧
    (∀ l m, ∃ b : ℤ, ∀ k < b, v (l,k) m = 0) ∧
    ∀ l m k n, ((v l m).coeff k) n ≠ 0 →
      weight l + m.sum (fun j e => (e : ℤ) * bulk j) + 2 * (k : ℤ) + n = w}

end HodgeAtoms
