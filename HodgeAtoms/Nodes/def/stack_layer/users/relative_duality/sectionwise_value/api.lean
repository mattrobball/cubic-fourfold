module

public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.sectionwise_value
import all HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.sectionwise_value

public section

open CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Value of the sectionwise morphism at a section pair: the sheafification unit applied
to the pullback of the global function along the first component of the pair. -/
theorem sectionwiseValue_hom_app_apply {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (s : globalFunctions V.V.obj)
    (W : (AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)ᵒᵖ)
    (sp : ((sectionPairFunctor g hX hX').obj V).obj.obj W) :
    (sectionwiseValue g hX hX' V s).hom.app W sp =
      ((CategoryTheory.toSheafify (etaleTopology X'.toSchPseudofunctor)
        (structurePresheaf X'.toSchPseudofunctor)).app W).hom
          (globalFunctionsMap sp.1.hom s) := by
  rfl

end HodgeAtoms.Stack
