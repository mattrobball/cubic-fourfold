module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.fixed_component_borel_descendant_pushforward
public import HodgeAtoms.Nodes.Concepts.fixed_component_localization_inclusion
public import HodgeAtoms.Nodes.Concepts.dm_action_realizes_coherent_action
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula
public import HodgeAtoms.Nodes.«def».stack_layer.coarse_moduli_factor_over
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.bicategory
public import HodgeAtoms.Nodes.«def».iritani.homogeneous_parameter_translation

public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import Mathlib.Algebra.Module.LinearMap.Rat

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open scoped TensorProduct MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "AS" => Over (AlgSpace.ofScheme.obj S)
local notation "A" => HomogeneousParameterLocalization ℂ
set_option quotPrecheck false in
local notation "Base(" G ")" => StackOver.ofSlice (G).val (G).property.1 (G).property.2
local notation "An(" X ")" => complexAlgebraicSpaceRealization.obj X
local notation "LocH(" X ")" => A ⊗[ℚ] OrdinaryCohomologyRing (An(X)) ℚ
set_option quotPrecheck false in
local notation "GTor(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin r))

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms

set_option quotPrecheck false in
local notation "BasePoint" => (⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩ : StackOver S)
set_option quotPrecheck false in
local notation "hS" => (schemeStack_isDeligneMumford S).isAlgebraicStack

/-- A virtual localization component with the coarse realization used to
evaluate its attaching descendant. The cycle and its realization are indexed
by the component inclusion into the specified fixed stack. -/
@[blueprint "fixed_end_borel_descendant_component"]
structure FixedEndBorelDescendantComponent {r : ℕ}
    (X : AffineEquivariantDMStack ℂ r) {L : StackOver S}
    (forget : StackOver.Hom L X.toStackOver) {F : AS}
    (attaching : StackOver.Hom L (StackOver.ofAlgSpace F))
    (c : ConnectedComponents (StackPoints L.X)) where
  inclusion : FixedComponentLocalizationInclusion X forget c
  proper : dmFiniteTypeProperStacks.IsProperStack (Base(inclusion.stack))
  coarse : AS
  coarseMap : StackOver.Hom (Base(inclusion.stack)) (StackOver.ofAlgSpace coarse)
  isCoarse : coarseModuliSpaceDMStack (Base(inclusion.stack))
    inclusion.isDM.1 inclusion.isDM.2.1 inclusion.isDM.2.2 coarse.left coarseMap.left
  coefficients : Localization (equivariantChowDenominators.{0} r) →+* A
  action : DmStackGroupAction (G := (GTor(r)).X) X.toStackOver.X X.toStackOver.toBase
  realizes : DmActionRealizesCoherentAction (X := X.stack) action X.action
  baseAction : DmStackGroupAction (G := (GTor(r)).X) (BasePoint).X (BasePoint).toBase
  baseAction_trivial : baseAction.smul = groupSchemeActionProjectionPseudofunctor (GTor(r)).X BasePoint
  map : EquivariantDmStackMorphism X.toStackOver.X (BasePoint).X X.toStackOver.toBase
    (BasePoint).toBase X.toStackOver.toBase action baseAction
  obstruction : EquivariantPerfectObstructionTheory (X := X.toStackOver) (Y := BasePoint)
    map X.isDM.1 hS (groupSchemeActionProduct_isDeligneMumford (GTor(r)) X.toStackOver X.isDM.1)
    (groupSchemeActionProduct_isDeligneMumford (GTor(r)) BasePoint (schemeStack_isDeligneMumford S)).isAlgebraicStack
    (inferInstance : Flat (GTor(r)).X.hom)
  localizedCycle :
    let inc := coherentActionUnderlyingMap (GTor(r)) inclusion.stack
      (trivialCoherentAction (yonedaGrp.obj (GTor(r))) inclusion.stack.val)
      X.stack X.action inclusion.equivariant
    let hTX := groupSchemeActionProduct_isDeligneMumford (GTor(r)) X.toStackOver X.isDM.1
    {x : LocalizedEquivariantChow (trivialEquivariantDMStack inclusion.stack inclusion.isDM r) //
      AbsoluteFixedComponentContribution (k := ℂ) r inclusion.stack inclusion.isDM inc X.isDM.1
        hS action hTX obstruction.underlying.presentation obstruction.underlying.morphism
        obstruction.sourceDescent.descentIso
        (trivialEquivariantDMStack inclusion.stack inclusion.isDM r) x}

variable {r : ℕ} {X : AffineEquivariantDMStack ℂ r} {L : StackOver S}
variable {forget : StackOver.Hom L X.toStackOver} {F : AS}
variable {attaching : StackOver.Hom L (StackOver.ofAlgSpace F)}
variable {c : ConnectedComponents (StackPoints L.X)}

/-- Cap, push and dualize on the actual component. The attaching evaluation
is obtained by composing the component inclusion with the given evaluation,
then factoring through the component's coarse space. -/
def FixedEndBorelDescendantComponent.pushforward
    (D : FixedEndBorelDescendantComponent X forget attaching c)
    (b n : ℕ) [T2Space (An(F))] [ChartedSpace (Fin b → ℝ) (An(F))] [CompactSpace (An(F))]
    (o : TauCeti.HomologicalOrientation (An(F)) (Fin b → ℝ) b)
    (inputs : Fin n → LocH(D.coarse))
    (normalEuler : LocH(F)) (ψ : LocH(D.coarse)) (atInfinity : Bool) :
    let z := algebraMap (MvPolynomial Bool ℂ) A (MvPolynomial.X false)
    let pole := (if atInfinity then -z else z) ⊗ₜ[ℚ] (1 : OrdinaryCohomologyRing (An(D.coarse)) ℚ) - ψ
    IsUnit pole → LocH(F) := by
  intro z pole hPole
  let ev := (coarseModuliFactorOver D.inclusion.isDM D.coarseMap D.isCoarse
    (@CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ D.inclusion.component attaching)).val
  let inc := coherentActionUnderlyingMap (GTor(r)) D.inclusion.stack
    (trivialCoherentAction (yonedaGrp.obj (GTor(r))) D.inclusion.stack.val)
    X.stack X.action D.inclusion.equivariant
  let classicalPush := fixedComponentBorelDescendantPushforward r D.inclusion.isDM D.proper D.coarseMap D.isCoarse
    D.coefficients b n o ev inc X.isDM.1 (schemeStack_isDeligneMumford S).isAlgebraicStack
    D.action (groupSchemeActionProduct_isDeligneMumford (GTor(r)) X.toStackOver X.isDM.1)
    D.obstruction.underlying.presentation D.obstruction.underlying.morphism
    ⟨D.obstruction.sourceDescent.descentIso, D.localizedCycle⟩ inputs normalEuler ψ z atInfinity hPole
  let compare := (DirectSum.map fun j =>
    (cochainModelComparison ℚ (An(F)) j).hom.hom.toAddMonoidHom).toRatLinearMap
  exact compare.baseChange A classicalPush

end HodgeAtoms
