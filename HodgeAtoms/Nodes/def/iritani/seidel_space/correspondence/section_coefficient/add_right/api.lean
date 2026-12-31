module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence
import all HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence
import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.IsSectionClass.add.api
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.api

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- Additivity of the infinity-fibre insertion for a finite set of section classes. -/
theorem seidelSectionCoefficient_add_right {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)] (E : SeidelVariety k Y)
    (e : {a : ℕ // 0 < a} → BorelCohomologyRing (ComplexPoint Y.over) ℂ)
    (odd : {a : ℕ // 0 < a} → Bool) (sec : EquivariantNumericalCurveGroup Y.over)
    (hfin : {ε | E.IsSectionClass ε sec}.Finite)
    (m : {a : ℕ // 0 < a} →₀ ℕ) (a₀ : SeidelFibreCohomology 0 (ComplexPoint Y.over))
    (aInf bInf : SeidelFibreCohomology k (ComplexPoint Y.over)) :
    seidelSectionCoefficient E e odd sec m a₀ (aInf + bInf) =
      seidelSectionCoefficient E e odd sec m a₀ aInf +
      seidelSectionCoefficient E e odd sec m a₀ bInf := by
  unfold seidelSectionCoefficient
  rw [← descendantBulkCoefficient_add]
  apply congrArg (descendantBulkCoefficient odd m)
  funext word
  rw [map_add]
  exact E.sectionCorrelator_add sec hfin _ [] _ _

end HodgeAtoms
