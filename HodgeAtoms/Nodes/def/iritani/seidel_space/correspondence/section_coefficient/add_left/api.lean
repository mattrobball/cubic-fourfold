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

/-- Additivity of the zero-fibre insertion for a finite set of section classes. -/
theorem seidelSectionCoefficient_add_left {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)] (E : SeidelVariety k Y)
    (e : {a : ℕ // 0 < a} → BorelCohomologyRing (ComplexPoint Y.over) ℂ)
    (odd : {a : ℕ // 0 < a} → Bool) (sec : EquivariantNumericalCurveGroup Y.over)
    (hfin : {ε | E.IsSectionClass ε sec}.Finite)
    (m : {a : ℕ // 0 < a} →₀ ℕ) (a₀ b₀ : SeidelFibreCohomology 0 (ComplexPoint Y.over))
    (aInf : SeidelFibreCohomology k (ComplexPoint Y.over)) :
    seidelSectionCoefficient E e odd sec m (a₀ + b₀) aInf =
      seidelSectionCoefficient E e odd sec m a₀ aInf +
      seidelSectionCoefficient E e odd sec m b₀ aInf := by
  unfold seidelSectionCoefficient
  rw [← descendantBulkCoefficient_add]
  apply congrArg (descendantBulkCoefficient odd m)
  funext word
  let := seidelFibreAction 0 (ComplexPoint Y.over)
  rw [iterate_map_add, map_add]
  simp only [List.cons_append]
  exact E.sectionCorrelator_add sec hfin [] _ _ _

end HodgeAtoms
