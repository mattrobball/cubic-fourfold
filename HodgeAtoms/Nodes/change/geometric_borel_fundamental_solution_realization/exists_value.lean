module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.point_polynomial
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.independent

public section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- Every geometric Borel descendant integral with cotangent classes only at the last mark has a
polynomial value: compatible geometric stages exist, and all of them give the same integral. -/
@[blueprint "geometric_borel_descendant_value_exists"]
theorem exists_geometricBorelDescendantValue (Y : SmoothProjectiveComplexVariety)
    [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (_action : letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      ∀ (g : 𝟙_ (Over S) ⟶ (T).X) (x : ComplexPoint Y.over),
        (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
          (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩) • x = g • x)
    (n : ℕ) (d : effectiveNumericalCurveClasses Y.structureMap)
    (v : Fin (n + 1) → BorelCohomologyRing (ComplexPoint Y.over) ℂ) (k : ℕ) :
    ∃ p : Polynomial ℂ,
      IsGeometricBorelDescendantValue Y (n + 1) d v (fun i => if i.val = n then k else 0) p := by
  obtain ⟨st, mk, c⟩ := exists_compatible_geometricBorelStages Y _action (n + 1) d v
    (fun i => if i.val = n then k else 0)
  obtain ⟨p, hp⟩ := borelPoint_aeval_surjective (geometricBorelDescendantIntegral Y (n + 1) d v _ st mk c)
  exact ⟨p, ⟨st, mk, c, hp⟩, fun st' mk' c' =>
    hp.trans (geometricBorelDescendantIntegral_independent Y (n + 1) d v _ st st' mk mk' c c')⟩

end HodgeAtoms
