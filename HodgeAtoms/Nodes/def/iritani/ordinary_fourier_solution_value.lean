module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term
import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Data.Finset.Grade
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.Data.Finsupp.Pointwise
public import Mathlib.Data.Multiset.Functor
public import Mathlib.Data.Multiset.Interval
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RingTheory.Artinian.Instances
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.Topology.UniformSpace.Ultra.Constructions

public noncomputable section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

set_option cleanup.letToHave false

open scoped Classical in
/-- Coefficientwise evaluation of M(τ)v, with the ordinary Novikov exponent
and scalar character specified by the target extension. The positive input is
arbitrary. In particular it can be any of the normalized regular factors.
The finite support condition precedes each summation. -/
@[blueprint "ordinary_fourier_solution_value"]
def OrdinaryFourierSolutionValue (Y : SmoothProjectiveComplexVariety)
    {L J : Type} [AddCommMonoid L] [LinearOrder J] (bulkDegree : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (out : L → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) : Prop :=
  let H := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
  let D := effectiveNumericalCurveClasses Y.structureMap
  ∃ (B : H ≃ₗ[ℂ] Module.Dual ℂ H) (cor : D → ℕ → List H → Module.Dual ℂ H),
    OrdinaryFundamentalSolutionInputs Y B cor ∧
    ∀ (N : ℕ) (b : Module.Basis (Fin N) ℂ H) (deg : Fin N → ℕ),
      (∀ a, ∃ c, b a = DirectSum.of _ (deg a) c) →
      ∀ l m z,
      let term := ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor τ v l m z
      (Function.support term).Finite ∧ out l m z = ∑ᶠ t, term t

end HodgeAtoms
