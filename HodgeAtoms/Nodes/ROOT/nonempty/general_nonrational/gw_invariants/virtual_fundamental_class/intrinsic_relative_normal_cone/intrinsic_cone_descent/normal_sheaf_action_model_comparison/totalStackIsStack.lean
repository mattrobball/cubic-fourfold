module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_is_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.site_equivalence_is_stack

public noncomputable section

open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans

universe vc uc vd ud v u

namespace HodgeAtoms.Stack

/-- The total stack of a pullback of a stack along a site equivalence is a
stack over the base site. -/
@[blueprint "normal_sheaf_action_model_comparison_total_stack_is_stack"]
theorem totalStackPullbackIsStack {C : Type uc} [Category.{vc} C] {D : Type ud} [Category.{vd} D]
    {K : GrothendieckTopology C} {J : GrothendieckTopology D}
    (X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u})
    (e : X.CoGrothendieck ≌ D) (hSite : e.functor.inducedTopology J =
      (Pseudofunctor.CoGrothendieck.forget X).inducedTopology K)
    (Y : Pseudofunctor (LocallyDiscrete Dᵒᵖ) Cat.{v, u}) (hY : Y.IsStack J)
    (hXgroupoid : ∀ T : C, IsGroupoid (X.obj ⟨op T⟩))
    (hYgroupoid : ∀ x : X.CoGrothendieck, IsGroupoid (Y.obj ⟨op (e.functor.obj x)⟩))
    (hX : X.IsStack K) :
    (totalStack (e.functor.op.toPseudofunctor.comp Y)).IsStack K := by
  haveI : Y.IsStack J := hY
  have hPic : (e.functor.op.toPseudofunctor.comp Y).IsStack
      ((Pseudofunctor.CoGrothendieck.forget X).inducedTopology K) :=
    isStack_of_siteEquivalence e hSite Y
  exact (totalStack_isStack K X _ hXgroupoid hYgroupoid hX hPic).2

end HodgeAtoms.Stack
