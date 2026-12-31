module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.spec
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.existence_of_expansion
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.expansion_of_recurrence
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.uniqueness

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj TensorProduct

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "ScalarPolynomial" => Polynomial ℂ

variable (Y : SmoothProjectiveComplexVariety)
  [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
  (action : letI : MulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ (T).X) (ComplexPoint Y.over) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))))
    ∀ (g : 𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ (T).X) (x : (ComplexPoint Y.over)),
      (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
        (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩) • x = g • x)

variable {J : Type} [LinearOrder J] (degree : J → ℕ) (bulk : J → (BorelCohomologyRing (ComplexPoint Y.over) ℂ))
  (hbulk : ∀ a q, q ≠ degree a → (bulk a) q = 0)
  (d : (effectiveNumericalCurveClasses Y.structureMap)) (m : J →₀ ℕ)

include action hbulk

/-- Virtual localization gives a unique rational coefficient with the descendant
Laurent expansion. Homogeneous Borel classes generate the localized loop module
over the homogeneous parameter localization. -/
@[blueprint "equivariant_fundamental_solution_coefficient_exists_unique"]
theorem equivariantFundamentalSolutionCoefficient_existsUnique :
    ∃! K : (LocalizedBorelLoopCohomology (ComplexPoint Y.over) ℂ) →ₗ[HomogeneousParameterLocalization ℂ] (LocalizedBorelLoopCohomology (ComplexPoint Y.over) ℂ),
      EquivariantFundamentalSolutionCoefficientSpec Y degree bulk d m K := by
  have hinputs := (geometricBorelFundamentalSolutionRealization Y action).2
  obtain ⟨D, c, hcD, hrec⟩ := descendantCorrelator_homogeneousRecurrence Y action
    (m.toMultiset.toList.length + 2) d
  obtain ⟨K, hK⟩ := equivariantFundamentalSolutionCoefficient_exists_of_expansion
    Y degree bulk d m hinputs fun B cor hB a n ha =>
      equivariantFundamentalSolutionCoefficient_expansion_of_recurrence Y degree bulk d m B cor hB
        ⟨D, c, hcD, fun xs hxs => hrec B cor hB xs (by omega)⟩ a n ha
  exact ⟨K, hK, fun K' hK' =>
    equivariantFundamentalSolutionCoefficientSpec_unique Y degree bulk d m K' K hK' hK⟩

/-- The rational `Q^d θ^m` coefficient of the actual equivariant descendant
fundamental solution, acting on localized Borel loops. -/
@[blueprint "equivariant_fundamental_solution_coefficient"]
def equivariantFundamentalSolutionCoefficient :
    (LocalizedBorelLoopCohomology (ComplexPoint Y.over) ℂ) →ₗ[HomogeneousParameterLocalization ℂ] (LocalizedBorelLoopCohomology (ComplexPoint Y.over) ℂ) :=
  (equivariantFundamentalSolutionCoefficient_existsUnique
    Y action degree bulk hbulk d m).exists.choose

/-- On homogeneous unlocalized inputs the rational coefficient expands to the
actual genus-zero descendant coefficient series. -/
@[blueprint "equivariant_fundamental_solution_coefficient_at_infinity"]
theorem equivariantFundamentalSolutionCoefficient_atInfinity :
    EquivariantFundamentalSolutionCoefficientSpec Y degree bulk d m
      (equivariantFundamentalSolutionCoefficient Y action degree bulk hbulk d m) :=
  (equivariantFundamentalSolutionCoefficient_existsUnique
    Y action degree bulk hbulk d m).exists.choose_spec

end HodgeAtoms
