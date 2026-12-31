module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.site_equivalence
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.pseudofunctor_is_stack_iff_forget
public import HodgeAtoms.Nodes.def.stack_layer.stack_action_quotient_descent_transport
public import TauCeti.CategoryTheory.FiberedCategory.Grothendieck
public import StacksFrontier.CategoryTheory.Sites.Cohomology.LocallyQuasiCompact.QcComparisonSituation

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- The universe-lifted composite pseudofunctor of a groupoid-valued stack is
a stack: its total category is equivalent over the base to the total category
of the original pseudofunctor. -/
@[blueprint "normal_sheaf_action_model_comparison_fbig_is_stack"]
theorem fbigIsStack {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base)) :
    ((F.comp catULift.{1}).comp catObjectULift.{2}).IsStack
      (Scheme.fppfTopology.over Base) := by
  haveI : ∀ S : Over Base, IsGroupoid (F.obj ⟨op S⟩) := fun S => hF _
  have hq : Stacks.CategoryTheory.Functor.IsStack
      (Pseudofunctor.CoGrothendieck.forget F) (Scheme.fppfTopology.over Base) :=
    (pseudofunctor_isStack_iff_forget F _).1 hStk
  have h := transport_isStack_of_equivalence_forget_eq
    (e := (cotangentBigFlatSiteEquivalence F).trans AsSmall.down.asEquivalence)
    (by exact cotangentBigFlatSiteEquivalence_forget F)
    (fun U => inferInstance) hq
  exact h.2

end HodgeAtoms.Stack
