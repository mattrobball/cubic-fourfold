module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_laurent_evaluation
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.LocalizedBorelLoopCohomology
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Data.Int.Range
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Nat

public noncomputable section

open CategoryTheory

namespace HodgeAtoms

/-- A specified polynomial part `p` and finitely supported residue family `a`
present a localized Borel loop `f` with respect to a family of normal
denominators `denominator` on a fixed component `F` with trivial `ℂˣ`-action:
every denominator in `a.support` is a unit, and `f` equals the evaluated
polynomial in `localizedLambda F` plus the evaluated residue sum against
`Ring.inverse (denominator k)`. -/
@[blueprint "fixed_divisor_borel_partial_fraction_presentation"]
def FixedDivisorBorelPartialFractionPresentation (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ((k : ℕ+) → LocalizedBorelLoopCohomology F ℂ) → LocalizedBorelLoopCohomology F ℂ →
    Polynomial (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)) →
    (ℕ+ →₀ LaurentPolynomial (OrdinaryCohomologyRing F ℂ)) → Prop := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  let ev := fixedDivisorBorelLaurentEvaluation F
  exact fun denominator f p a =>
    (∀ k ∈ a.support, IsUnit (denominator k)) ∧
    f = p.sum (fun n b => ev b * localizedLambda F ^ n) +
      a.sum (fun k b => ev b * Ring.inverse (denominator k))

end HodgeAtoms
