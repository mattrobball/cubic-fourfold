module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmBaseDifferentials
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_equivariant_inclusion_public.TorusObstructionFixedData

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

set_option quotPrecheck false in
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2

set_option quotPrecheck false in
local notation "Base" k:max => (⟨schemeStack (Spec (CommRingCat.of k)),
  𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor⟩ :
    StackOver (Spec (CommRingCat.of k)))



namespace TorusObstructionFixedData

variable {k : Type u} [Field k] (D : TorusObstructionFixedData k)




/-- The inclusion `i : F ⟶ X`, as a morphism of stacks over the field. -/
def underlyingInclusion : StackOver.Hom (OnBase D.inclusion.stack) (OnBase D.space.stack) :=
  coherentActionUnderlyingMap (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))
    D.inclusion.stack (trivialCoherentAction _ D.inclusion.stack.val) D.space.stack
    (D.space.action.restrictGroup (yonedaGrp.map D.isogeny)) D.inclusion.equivariant

/-- The defining equation of the underlying map of the equivariant fixed-stack inclusion. -/
theorem underlyingInclusion_spec :
    D.underlyingInclusion =
      coherentActionUnderlyingMap (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))
        D.inclusion.stack (trivialCoherentAction _ D.inclusion.stack.val) D.space.stack
        (D.space.action.restrictGroup (yonedaGrp.map D.isogeny)) D.inclusion.equivariant := by
  rfl


/-- The derived restriction `Li^*E` of the obstruction complex to the fixed stack. -/
def restrictedComplex : DerivedCategory (DifferentialStackModules (OnBase D.inclusion.stack).X) :=
  (dmStackDerivedPullback D.underlyingInclusion.left D.space.isDM.1 D.inclusion.isDM.1).obj
    D.theory.E

/-- The defining equation of the derived restriction of the obstruction complex. -/
theorem restrictedComplex_spec :
    D.restrictedComplex =
      (dmStackDerivedPullback D.underlyingInclusion.left D.space.isDM.1 D.inclusion.isDM.1).obj
        D.theory.E := by
  rfl

/-- The map `Li^*E ⟶ i^*Ω_{X/k}` to the module in degree zero: the derived restriction of `φ`
followed by the canonical map of the truncated cotangent complex to the differentials. -/
def restrictedToDifferentials : D.restrictedComplex ⟶
    dmDegreeZero ((dmModulePullback D.underlyingInclusion.left D.space.isDM.1
      D.inclusion.isDM.1).obj (dmBaseDifferentials D.space.isDM.1 D.space.toStackOver.toBase)) :=
  (dmStackDerivedPullback D.underlyingInclusion.left D.space.isDM.1 D.inclusion.isDM.1).map
      (D.theory.phi ≫ (existsUnique_dmTruncation_desc (dmCotangentToDifferentials
        (X := D.space.toStackOver) D.space.isDM.1 D.theory.presentation)).exists.choose) ≫
    dmDegreeZeroPullback D.underlyingInclusion.left D.space.isDM.1 D.inclusion.isDM.1 _

/-- The restriction map to relative differentials, expressed through the defining coherent-action
underlying map of the equivariant inclusion. -/
def restrictedToDifferentialsByUnderlying : D.restrictedComplex ⟶
    dmDegreeZero ((dmModulePullback
      (coherentActionUnderlyingMap
        (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))
        D.inclusion.stack (trivialCoherentAction _ D.inclusion.stack.val) D.space.stack
        (D.space.action.restrictGroup (yonedaGrp.map D.isogeny)) D.inclusion.equivariant).left
      D.space.isDM.1 D.inclusion.isDM.1).obj
        (dmBaseDifferentials D.space.isDM.1 D.space.toStackOver.toBase)) := by
  simpa only [D.underlyingInclusion_spec] using D.restrictedToDifferentials

end TorusObstructionFixedData

end HodgeAtoms
