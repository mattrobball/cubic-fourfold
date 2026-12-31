module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback_public.pullbackStackOver
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback_public.pullbackStackOver

public section

open CategoryTheory AlgebraicGeometry Opposite Bicategory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

theorem restrictSectionOfStackOver_hom_app_snd {W : Scheme.{0}} (Z : StackOver.{0} W)
    {V V' : Scheme.{0}} (f : V' ⟶ V) (s : Γ(V, ⊤))
    (z : Z.X.toSchPseudofunctor.obj ⟨op V⟩) :
    ((restrictSectionOfStackOver Z f s).hom.app z).snd = 𝟙 _ := by
  rfl

end HodgeAtoms.Stack
