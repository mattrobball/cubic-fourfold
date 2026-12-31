module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.api
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.fixed.degree_zero_compat
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory

/-!
# The restricted linearization of the differentials

A linearization of the differentials of `X` restricted to a fixed component is the restricted one if
it corresponds to the pullbacks of functions along the projection and the action.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms.EquivariantFixedComponentData

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

variable {k : Type} [Field k] {r : ℕ} (D : EquivariantFixedComponentData k r)

set_option quotPrecheck false in
local notation "WTor" => splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))
set_option quotPrecheck false in
local notation "Base" => (⟨schemeStack (Spec (CommRingCat.of k)),
  𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor⟩ :
    StackOver (Spec (CommRingCat.of k)))

/-- The differentials of `X` pulled back to the component. -/
noncomputable abbrev restrictedDifferentials : DifferentialStackModules D.fixedStack.X :=
  (dmModulePullback D.fixedInclusion.left D.space.isDM.1 D.fixedStack_isDM.1).obj
    (dmBaseDifferentials D.space.isDM.1 D.space.toStackOver.toBase)

/-- Linearizations of the restricted differentials for the trivial action on the component. -/
abbrev DifferentialsLinearization :=
  DmStackModuleLinearization (Spec (CommRingCat.of k)) (WTor).X D.fixedStack_isDM.1 D.fixedAction
    (groupSchemeActionProduct_isDeligneMumford WTor D.fixedStack D.fixedStack_isDM.1)
    (groupSchemeActionTriple_isDeligneMumford WTor D.fixedStack D.fixedStack_isDM.1)
    D.restrictedDifferentials

variable {D} in
/-- A linearization `n` of the restricted differentials is the restriction of the action on
functions along the squares `Q`: it corresponds, around the two squares, to the pullback of functions
along the projection and the action into the relative differentials of the action product. -/
def ActionSquares.IsRestrictedDifferentials (Q : D.ActionSquares)
    (n : D.DifferentialsLinearization) : Prop :=
  CorrespondsOnDifferentials D.fixedStack_isDM.1 D.space.isDM.1
    (groupSchemeActionProduct_isDeligneMumford WTor D.fixedStack D.fixedStack_isDM.1)
    (groupSchemeActionProduct_isDeligneMumford D.torus.val D.space.toStackOver D.space.isDM.1)
    (groupSchemeActionProduct_isDeligneMumford D.torus.val Base
      (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))))
    D.fixedInclusion.left Q.onProduct D.ambientProjection D.action.smul D.fixedProjection
    D.fixedAction.smul Q.projections Q.fixing D.space.toStackOver.toBase D.structureMap.onProduct
    n.lin.hom

variable {D} in
/-- The defining condition of `ActionSquares.IsRestrictedDifferentials`. -/
theorem ActionSquares.isRestrictedDifferentials_iff (Q : D.ActionSquares)
    (n : D.DifferentialsLinearization) : Q.IsRestrictedDifferentials n ↔
    CorrespondsOnDifferentials D.fixedStack_isDM.1 D.space.isDM.1
      (groupSchemeActionProduct_isDeligneMumford WTor D.fixedStack D.fixedStack_isDM.1)
      (groupSchemeActionProduct_isDeligneMumford D.torus.val D.space.toStackOver D.space.isDM.1)
      (groupSchemeActionProduct_isDeligneMumford D.torus.val Base
        (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))))
      D.fixedInclusion.left Q.onProduct D.ambientProjection D.action.smul D.fixedProjection
      D.fixedAction.smul Q.projections Q.fixing D.space.toStackOver.toBase D.structureMap.onProduct
      n.lin.hom :=
  Iff.rfl

end HodgeAtoms.EquivariantFixedComponentData
