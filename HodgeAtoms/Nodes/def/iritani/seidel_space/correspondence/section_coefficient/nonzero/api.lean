module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence
import all HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.IsSectionClass
import all HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.IsSectionClass
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.api

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- A nonzero bulk coefficient requires an effective numerical section class. -/
theorem seidelSectionCoefficient_exists_section_of_ne_zero {k : ℤ}
    {Y : SmoothProjectiveComplexVariety} [ModObj (T).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (E : SeidelVariety k Y)
    (e : {a : ℕ // 0 < a} → BorelCohomologyRing (ComplexPoint Y.over) ℂ)
    (odd : {a : ℕ // 0 < a} → Bool) (sec : EquivariantNumericalCurveGroup Y.over)
    (m : {a : ℕ // 0 < a} →₀ ℕ) (a₀ : SeidelFibreCohomology 0 (ComplexPoint Y.over))
    (aInf : SeidelFibreCohomology k (ComplexPoint Y.over))
    (h : seidelSectionCoefficient E e odd sec m a₀ aInf ≠ 0) :
    ∃ ε, E.IsSectionClass ε sec := by
  classical
  by_contra! hn
  apply h
  unfold seidelSectionCoefficient
  apply descendantBulkCoefficient_eq_zero_of_forall_evaluate_eq_zero
  intro word _
  unfold SeidelVariety.sectionCorrelator
  apply finsum_eq_zero_of_forall_eq_zero
  intro ε
  exact ite_eq_right (hn ε)

end HodgeAtoms
