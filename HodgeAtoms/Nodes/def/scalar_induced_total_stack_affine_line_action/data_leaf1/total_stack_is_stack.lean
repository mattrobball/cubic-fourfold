module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_fibres_groupoid
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_is_prestack
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_ess_surj
public import Mathlib.CategoryTheory.Sites.Descent.IsStack

@[expose] public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe vc uc v u

/-- Effective descent for the total pseudofunctor, over the topology inherited from the base. -/
@[blueprint "total_stack_is_stack"]
theorem totalStack_isStack {C : Type uc} [Category.{vc} C] (K : GrothendieckTopology C)
    (X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u})
    (P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{v, u})
    (hXgroupoid : ∀ T : C, IsGroupoid (X.obj ⟨op T⟩))
    (hPgroupoid : ∀ x : X.CoGrothendieck, IsGroupoid (P.obj ⟨op x⟩))
    (hX : X.IsStack K)
    (hP : P.IsStack ((Pseudofunctor.CoGrothendieck.forget X).inducedTopology K)) :
    (∀ T : C, IsGroupoid ((totalStack P).obj ⟨op T⟩)) ∧ (totalStack P).IsStack K := by
  have hgroupoid : ∀ T : C, IsGroupoid ((totalStack P).obj ⟨op T⟩) :=
    totalStack_fibres_groupoid X P hXgroupoid hPgroupoid
  have hpre : (totalStack P).IsPrestack K :=
    totalStack_isPrestack K X P hX hP
  haveI := hpre
  refine ⟨hgroupoid, { essSurj_of_sieve := ?_ }⟩
  intro S R hR
  exact totalStack_essSurj K X P hX hP R hR

end HodgeAtoms.Stack
