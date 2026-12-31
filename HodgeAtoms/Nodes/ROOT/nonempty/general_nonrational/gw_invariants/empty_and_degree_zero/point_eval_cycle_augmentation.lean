module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.point_eval_diagonal_normalization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_evaluation_cycle
import TauCeti.AlgebraicTopology.Singular.Reduced
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.evaluationCycleClass

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped DirectSum Pseudofunctor.StrongTrans

namespace HodgeAtoms

local notation "SeparatedDM(" X ")" =>
  (IsDeligneMumford (StackOver.X X) ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
    dmFiniteTypeProperStacks.IsFiniteTypeStack X)

local notation "Cell(" X "," Z ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor X) (G := StackInGroupoids.toSchPseudofunctor Z)) f g

/-- For the one-point target, the evaluation cycle class of the virtual class is the point
fundamental class: its augmentation is `1`. -/
@[blueprint "point_eval_cycle_augmentation"]
theorem pointEvalCycle_augmentation (Y : SmoothProjectiveComplexVariety)
    (hIso : IsIso Y.structureMap) :
    ((TopCat.of (ComplexPoint (schemePower Y.over 3))).singularHomology₀ε
      (ModuleCat.of ℚ ℚ)).hom
        (evaluationCycleClass Y 3 0 0 (virtualFundamentalClass Y 3 0 0)) = 1 := by
  rcases pointEvalCycle_augmentation_of_diagonal_formula Y hIso
      (degreeZero_threePoint_evaluationCycle Y) with ⟨x, hclass⟩
  rw [hclass]
  exact TauCeti.singularHomology₀Section_singularHomology₀ε_apply ℚ
    (TopCat.of (ComplexPoint (schemePower Y.over 3))) (ModuleCat.of ℚ ℚ) x 1

end HodgeAtoms
