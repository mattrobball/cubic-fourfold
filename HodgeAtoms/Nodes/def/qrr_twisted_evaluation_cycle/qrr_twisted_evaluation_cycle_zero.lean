module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_evaluation_cycle
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.qrr_zero_aux.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_evaluation_cycle.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation.api.dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.stabilization_pullback_evaluation_cycle_helpers
import HodgeAtoms.Blueprint.Attr

public section

open AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack

namespace HodgeAtoms

/-- For `j = 0` the twisted evaluation cycle is the descendant evaluation cycle. The two lie in the
Chow groups of degrees `D - |b| - 0` and `D - |b|`. -/
@[blueprint "qrr_twisted_evaluation_cycle_zero"]
theorem qrrTwistedEvaluationCycle_zero
    (F : SmoothProjectiveComplexVariety) (W : Finset ℤ) (hW : 0 ∉ W)
    (V : W → FiniteLocallyFreeSheaf F.scheme) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint F.over))
    (b : Fin n → ℕ) :
    HEq (qrrTwistedEvaluationCycle F W hW V n β b 0) (descendantEvaluationCycle F n β b) := by
  classical
  let hd := Smooth.exists_smoothOfRelativeDimension F.structureMap
  letI : SmoothOfRelativeDimension hd.choose F.structureMap := hd.choose_spec
  let Fn := schemePower F.over n
  have hFnProps := schemePower_projective_integral F n
  letI : IsLocallyNoetherian Fn.left := hFnProps.2.1
  letI : LocallyOfFiniteType Fn.hom := hFnProps.2.2.2.1
  letI : Fn.left.Over (Spec (.of ℂ)) := ⟨Fn.hom⟩
  letI : LocallyOfFiniteType (Fn.left ↘ Spec (.of ℂ)) := hFnProps.2.2.2.1
  have h1 := qrrTwistedEvaluationCycle_zero_eq_descendantPsiCapClass F W hW V n β b
  refine HEq.trans h1 ?_
  · rw [descendantEvaluationCycle_eq F n β b]
    dsimp only
    rw [gwVirtualDimension_eq F hd.choose n β]
    apply heq_of_eq
    rw [chowGroupSchemeStackHom_eq_chosen_toAddMonoidHom ℂ (schemePower F.over n).left]

end HodgeAtoms
