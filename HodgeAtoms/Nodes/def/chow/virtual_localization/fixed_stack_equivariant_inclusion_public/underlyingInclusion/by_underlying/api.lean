module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_equivariant_inclusion_public.underlyingInclusion
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_equivariant_inclusion_public.underlyingInclusion

/-!
# The restricted obstruction arrow along the map underlying the equivariant inclusion
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2

namespace TorusObstructionFixedData

variable {k : Type u} [Field k] (D : TorusObstructionFixedData k)

/-- A property of the map to the restricted differentials along the underlying inclusion holds for
the map expressed through the underlying map of the equivariant inclusion. -/
theorem restrictedToDifferentialsByUnderlying_of
    (P : ∀ i : StackOver.Hom (OnBase D.inclusion.stack) (OnBase D.space.stack),
      (D.restrictedComplex ⟶ dmDegreeZero ((dmModulePullback i.left D.space.isDM.1
        D.inclusion.isDM.1).obj
          (dmBaseDifferentials D.space.isDM.1 D.space.toStackOver.toBase))) → Prop)
    (h : P D.underlyingInclusion D.restrictedToDifferentials) :
    P (coherentActionUnderlyingMap (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))
        D.inclusion.stack (trivialCoherentAction _ D.inclusion.stack.val) D.space.stack
        (D.space.action.restrictGroup (yonedaGrp.map D.isogeny)) D.inclusion.equivariant)
      D.restrictedToDifferentialsByUnderlying :=
  h

end TorusObstructionFixedData

end HodgeAtoms
