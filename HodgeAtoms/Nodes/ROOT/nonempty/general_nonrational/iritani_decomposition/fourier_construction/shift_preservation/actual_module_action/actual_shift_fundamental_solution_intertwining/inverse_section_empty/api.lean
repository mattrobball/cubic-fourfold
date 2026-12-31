module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence
import all HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.IsSectionClass
import all HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.IsSectionClass
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.api

public noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
namespace HodgeAtoms

/-- Every bulk coefficient vanishes if no effective class represents the
prescribed equivariant section class. -/
theorem seidelSectionCoefficient_eq_zero_of_no_section
    {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (E : SeidelVariety k Y)
    (e : {a : ℕ // 0 < a} → BorelCohomologyRing (ComplexPoint Y.over) ℂ)
    (odd : {a : ℕ // 0 < a} → Bool) (sec : EquivariantNumericalCurveGroup Y.over)
    (m : {a : ℕ // 0 < a} →₀ ℕ) (a₀ : SeidelFibreCohomology 0 (ComplexPoint Y.over))
    (aInf : SeidelFibreCohomology k (ComplexPoint Y.over))
    (hn : ¬ ∃ ε, E.IsSectionClass ε sec) :
    seidelSectionCoefficient E e odd sec m a₀ aInf = 0 := by
  unfold seidelSectionCoefficient
  refine descendantBulkCoefficient_eq_zero_of_forall_evaluate_eq_zero _ _ _ fun word _ => ?_
  unfold SeidelVariety.sectionCorrelator
  exact finsum_eq_zero_of_forall_eq_zero fun ε => if_neg fun h => hn ⟨ε,h⟩

end HodgeAtoms
