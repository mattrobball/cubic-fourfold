module

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj
import all HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj
import all HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback

/-!
# The module pullback adjunction of a morphism of stacks
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack

universe u

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

unseal dmModulePullback in
/-- The adjunction between module pullback and module direct image along a morphism of
Deligne-Mumford stacks is the one of the induced morphism of small étale ringed topoi. -/
theorem dmModulePullbackAdj_heq {Y Z : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom Y Z) (hZ : IsDeligneMumford Z) (hY : IsDeligneMumford Y) :
    HEq (dmModulePullbackAdj g hZ hY)
      (Sheaf.modulePullbackDirectImageAdjunction (structureSheafCommRing Z.toSchPseudofunctor)
        (structureSheafCommRing Y.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism g hZ hY)) := by
  have h1 : dmModulePullbackAdj g hZ hY =
      @id (dmModulePullback g hZ hY ⊣
          Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hZ hY))
        (Sheaf.modulePullbackDirectImageAdjunction (structureSheafCommRing Z.toSchPseudofunctor)
          (structureSheafCommRing Y.toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism g hZ hY)) := by
    delta dmModulePullbackAdj
    exact Eq.refl _
  exact (heq_of_eq h1).trans HEq.rfl

end HodgeAtoms
