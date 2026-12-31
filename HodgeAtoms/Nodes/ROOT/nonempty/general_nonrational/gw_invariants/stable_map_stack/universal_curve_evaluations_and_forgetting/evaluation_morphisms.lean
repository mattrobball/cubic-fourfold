module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_sections_public.universalSections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_target_morphism_public.universalTargetMorphism

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- The evaluation morphisms at the markings of the fixed-degree stable-map stack.
For each `i : Fin n`, compose the universal section `sigma_i` with the universal target
morphism `F`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.evaluation_morphisms"]
def evaluationMorphisms (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI := degreeStableMapProperty_isClosed Y n β
    let M := (degreeStableMapProperty Y n β).fullsubcategory.comp (catULift.{1})
    Fin n → M.StrongTrans (universalTargetCodomain Y) := by
  letI := private_decl% (degreeStableMapProperty_isClosed Y n β)
  let M := (degreeStableMapProperty Y n β).fullsubcategory.comp (catULift.{1})
  let sections := universalSections Y n β
  exact fun i =>
    Pseudofunctor.StrongTrans.vcomp (sections i) (universalTargetMorphism Y n β)

end HodgeAtoms.Stack
