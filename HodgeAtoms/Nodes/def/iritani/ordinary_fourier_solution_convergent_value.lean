module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Analysis.Complex.Basic
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Bicategory.End
public import Mathlib.CategoryTheory.Bicategory.Opposites
public import Mathlib.CategoryTheory.DifferentialObject
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
public import Mathlib.Data.Finsupp.Pointwise
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.MvPolynomial
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Other.AlgebraicGeometry.SmoothProjectiveVariety

public noncomputable section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

set_option cleanup.letToHave false

open scoped Classical in
/-- Coefficients of `M(τ)v` when the constant coefficient of `τ` need not be small.
The part with `n` insertions of that constant coefficient is a finite sum at each
coefficient, and these parts are summed over `n` in the cohomology of `Y`. -/
@[blueprint "ordinary_fourier_solution_convergent_value"]
def OrdinaryFourierSolutionConvergentValue (Y : SmoothProjectiveComplexVariety)
    {L J : Type} [AddCommMonoid L] [LinearOrder J] (bulkDegree : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (out : L → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) : Prop :=
  ∃ parts : L × ℕ → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ,
    OrdinaryFourierSolutionValue Y bulkDegree (fun d => (exponent d, (0 : ℕ))) (fun _ => 1)
      (fun l m => if l.2 = (if l.1 = 0 ∧ m = 0 then 1 else 0) then τ l.1 m else 0)
      (fun l m => if l.2 = 0 then v l.1 m else 0) parts ∧
    ∀ l m z (coordinate : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ →ₗ[ℂ] ℂ),
      HasSum (fun n : ℕ => coordinate (parts (l, n) m z)) (coordinate (out l m z))

end HodgeAtoms
