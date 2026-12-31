module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.absolute_restricted_virtual_localization_term
public import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization
public import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization.coherent_cells
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.fixed.restricted_differentials
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmConormalDifferential
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076»
import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization.api
import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization.resolution_linearization
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.cycle.term_of_fixed_morphism
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.fixed.cohomology
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.restriction.bundles
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.restriction.presentation
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.restriction.resolution
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.restriction.linearization.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction.api

/-!
# The absolute localization term of a restricted linearization
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms.EquivariantFixedComponentData

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

variable {k : Type} [Field k] {r : ℕ} (D : EquivariantFixedComponentData k r)

local notation "WTor" => splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))

/-- The absolute localization term exists for the descent of a restricted linearization. -/
theorem exists_absoluteTerm_of_restrictedLinearization (R : D.RestrictedLinearization)
    (hV : ∀ l : ℤ, l ≠ -1 → l ≠ 0 → Limits.IsZero (R.presentation.complex.X l))
    (hi : Stack.IsClosedImmersion D.fixedInclusion.left)
    (n : D.DifferentialsLinearization) (hn : R.squares.IsRestrictedDifferentials n)
    (qn : SheafOfModules.isQuasicoherent
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing D.fixedStack.X.toSchPseudofunctor))
      D.restrictedDifferentials)
    (u : dmConormalModule D.fixedInclusion.left D.space.isDM.1 D.fixedStack_isDM.1 ≅
      moduleMovingSubsheaf r D.inclusion.stack D.fixedStack_isDM.1 D.restrictedDifferentials qn n)
    (hu : u.hom ≫ moduleMovingSubsheafInclusion r D.inclusion.stack D.fixedStack_isDM.1
        D.restrictedDifferentials qn n =
      dmConormalDifferential D.fixedStack_isDM.1 D.space.isDM.1
        (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))) D.fixedInclusion.left
        D.space.toStackOver.toBase) :
    ∃ x, AbsoluteRestrictedVirtualLocalizationTerm r D.inclusion.stack D.inclusion.isDM
      D.space.isDM.1 (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack
      D.fixedInclusion D.theory.underlying.presentation D.theory.underlying.morphism R.descent
      (trivialEquivariantDMStack D.inclusion.stack D.inclusion.isDM r) x := by
  have : ConnectedSpace (StackPoints (StackOver.ofSlice D.inclusion.stack.val
      D.inclusion.stack.property.1 D.inclusion.stack.property.2).X) :=
    fixedComponent_connectedSpace D.inclusion.component.left D.component D.inclusion.isComponent
  have H := D.fixedMorphism_cohomology_of_moving R hi
    (eqToIso (Over.w D.fixedInclusion) ≪≫
      (Pseudofunctor.StrongTrans.rightUnitor D.fixedStack.toBase).symm) n hn qn u hu
  exact exists_absoluteTerm_of_fixedMorphism r D.inclusion.stack D.inclusion.isDM D.space.isDM.1 _
    D.fixedInclusion D.theory.underlying.presentation D.theory.underlying.morphism R.descent
    R.presentation hV D.cotangent H

end HodgeAtoms.EquivariantFixedComponentData
