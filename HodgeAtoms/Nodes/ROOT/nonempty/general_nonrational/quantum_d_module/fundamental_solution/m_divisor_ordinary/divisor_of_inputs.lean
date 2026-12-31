module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.effective_curve_antidiagonal
public import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.m_divisor_ordinary.divisor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_cor_divisor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_cor_string_divisor
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.ample

/-!
# The ordinary divisor equation for the genus-zero fundamental solution without extra hypotheses
-/

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open scoped BigOperators

public noncomputable section

namespace HodgeAtoms

/-- The ordinary divisor equation of the genus-zero fundamental solution, obtained by
specializing the general divisor equation to the correlator identified by
`OrdinaryFundamentalSolutionInputs` and the numerical pairing. -/
@[blueprint "HodgeAtoms.genusZeroFundamentalSolution_divisor"]
theorem genusZeroFundamentalSolution_divisor
    (Y : SmoothProjectiveComplexVariety)
    {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ)
    (hb : ∀ i, ∃ e : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (deg i)),
      b i = DirectSum.of
        (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) (deg i) e)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (ξ : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2))
    (a : Fin N) (d : effectiveNumericalCurveClasses Y.structureMap)
    (m : Fin N →₀ ℕ) (j : ℕ) :
    letI : IsLocallyNoetherian Y.over.left := inferInstanceAs (IsLocallyNoetherian Y.scheme)
    letI : LocallyOfFiniteType (Y.over.left ↘ Spec (CommRingCat.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType Y.structureMap)
    letI : SecondCountableTopology (ComplexPoint Y.over) :=
      ComplexPoint.secondCountableTopology Y.over
    letI : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom :=
      inferInstance
    ∑ i : Fin N,
      b.repr (DirectSum.of
        (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) 2 ξ) i •
      (((fourierLeftBulkCoefficient
          (fun k => if decide (deg k % 2 = 1) then (1 : ℤ) else 0) i m : ℤ) : ℂ) •
        genusZeroFundamentalSolution B b (fun j => decide (deg j % 2 = 1)) cor (b a)
          (decide (deg a % 2 = 1)) d (m + Finsupp.single i 1) (j + 1)) =
      (Classical.choose (numericalPairing Y.over (TopologicalSpace.dim Y.over.left)).2)
          ξ d.1 •
        genusZeroFundamentalSolution B b (fun j => decide (deg j % 2 = 1)) cor (b a)
          (decide (deg a % 2 = 1)) d m (j + 1) +
      DirectSum.of
        (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) 2 ξ *
        genusZeroFundamentalSolution B b (fun j => decide (deg j % 2 = 1)) cor (b a)
          (decide (deg a % 2 = 1)) d m j := by
  classical
  have : IsLocallyNoetherian Y.over.left :=
    inferInstanceAs (IsLocallyNoetherian Y.scheme)
  have : LocallyOfFiniteType (Y.over.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType Y.structureMap)
  have : SecondCountableTopology (ComplexPoint Y.over) :=
    ComplexPoint.secondCountableTopology Y.over
  have : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom :=
    inferInstance
  obtain ⟨ω⟩ := smoothProjectiveComplexVariety_exists_ample Y
  exact genusZeroFundamentalSolution_divisor_of_cor Y b deg
    (fun j => decide (deg j % 2 = 1)) (fun t => rfl) hb B cor hIn ω ξ
    (fun d => (Classical.choose
      (numericalPairing Y.over (TopologicalSpace.dim Y.over.left)).2) ξ d.1)
    (fun d k xs h => ordinaryCor_string Y B cor hIn d k xs h)
    (fun d k xs h y => ordinaryCor_divisor Y B cor hIn d k ξ xs h y)
    ⟨ordinaryCor_zero_three_zero Y B cor hIn,
      ordinaryCor_zero_three_succ Y B cor hIn⟩
    (ordinaryPairing_even_mul_left Y B cor hIn (q := 2) (by decide) ξ)
    a d m j

end HodgeAtoms
