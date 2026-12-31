module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_action_realizes_coherent_action
public import HodgeAtoms.Nodes.Concepts.fixed_component_localization_inclusion
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.has_separated_unramified_diagonal
public import HodgeAtoms.Nodes.Concepts.equivariant_perfect_obstruction_theory_public.EquivariantPerfectObstructionTheory
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps_public.toOriginalOver
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import Hironaka.AnalyticSpace.KSpace
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.CategoryTheory.Limits.Shapes.SingleObj
public import Mathlib.Topology.Category.TopCat.Monoidal
public import Mathlib.Topology.ContinuousMap.Compact

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

set_option quotPrecheck false in
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2

set_option quotPrecheck false in
local notation "Base" k:max => (⟨schemeStack (Spec (CommRingCat.of k)),
  𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor⟩ :
    StackOver (Spec (CommRingCat.of k)))

/-- The choices entering the fixed virtual class of one component: an equivariant perfect
obstruction theory for a split-torus action over a field, a stabilizing isogeny, a connected
component of the reparametrized fixed stack and a cotangent presentation of that component. -/
@[blueprint "equivariant_fixed_component_data"]
structure EquivariantFixedComponentData (k : Type) [Field k] (r : ℕ) where
  /-- The split torus `T`. -/
  torus : {T : Grp (Over (Spec (CommRingCat.of k))) // IsSplitTorusOver T}
  /-- The structure map of `T` is flat. -/
  flat : Flat torus.val.X.hom
  /-- The separated finite-type Deligne–Mumford stack `X` with its coherent action. -/
  space : EquivariantDMStack (Spec (CommRingCat.of k)) torus
  /-- The relative diagonal of `X` is separated and unramified. -/
  diagonal : HasSeparatedUnramifiedDiagonal space.toStackOver.toBase
  /-- `X` is locally of finite presentation over the field. -/
  finitePresentation : ∃ U : SmoothAtlas space.toStackOver.X.toSchPseudofunctor,
    LocallyOfFinitePresentation (space.toStackOver.str
      ((U.map.app ⟨op U.U⟩).toFunctor.obj
        (show ULift.{1} (Discrete (U.U ⟶ U.U)) from ⟨⟨𝟙 U.U⟩⟩)))
  /-- The action morphism of `T` on `X`. -/
  action : DmStackGroupAction (G := torus.val.X) space.toStackOver.X space.toStackOver.toBase
  /-- It is the action morphism of the coherent action. -/
  realizes : DmActionRealizesCoherentAction (X := space.stack) action space.action
  /-- The trivial action on the base point. -/
  baseAction : DmStackGroupAction (G := torus.val.X) (Base k).X (Base k).toBase
  baseAction_trivial : baseAction.smul =
    groupSchemeActionProjectionPseudofunctor torus.val.X (Base k)
  /-- The structure map of `X` is equivariant. -/
  structureMap : EquivariantDmStackMorphism space.toStackOver.X (Base k).X
    space.toStackOver.toBase (Base k).toBase space.toStackOver.toBase action baseAction
  /-- The equivariant perfect obstruction theory with its full arrow and its linearized bundles. -/
  theory : EquivariantPerfectObstructionTheory (X := space.toStackOver) (Y := Base k)
    structureMap space.isDM.1
    (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack
    (groupSchemeActionProduct_isDeligneMumford torus.val space.toStackOver space.isDM.1)
    (groupSchemeActionProduct_isDeligneMumford torus.val (Base k)
      (schemeStack_isDeligneMumford (Spec (CommRingCat.of k)))).isAlgebraicStack flat
  /-- The isogeny `ρ` from the split torus of rank `r`, in coordinates. -/
  isogeny : TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r)) ⟶ torus.val
  isIsogeny : TauCeti.GroupScheme.IsIsogeny isogeny
  /-- A pointwise bicolimit presentation and its forgetful morphism. -/
  fixedStackPresentation :
    @ReparametrizedHomotopyFixedData _ _ (torusReparametrizations_isFiltered torus.property).1 space.stack space.action
  /-- The isogeny stabilizes the fixed stack. -/
  stabilizes :
    letI := (torusReparametrizations_isFiltered torus.property).1
    let s := TorusReparametrizations.ofIsogeny isogeny
      ⟨ULift.{0} (Fin r), inferInstance,
        ⟨(splitTorusOverSpecIso k (ULift.{0} (Fin r))).symm⟩⟩ isIsogeny
    ∀ U : (Over (Spec (CommRingCat.of k)))ᵒᵖ,
      (((stackUnderlying (Scheme.fppfTopology.over (Spec (CommRingCat.of k)))).map
        (fixedStackPresentation.colimit.cocone.leg s)).app ⟨U⟩).toFunctor.IsEquivalence
  /-- The connected component. -/
  component :
    letI := (torusReparametrizations_isFiltered torus.property).1
    ConnectedComponents (StackPoints
      fixedStackPresentation.stackOver.X)
  /-- The component as an equivariant closed substack of `X` with the action pulled back
  along `ρ`. -/
  inclusion :
    letI := (torusReparametrizations_isFiltered torus.property).1
    FixedComponentLocalizationInclusion
      (⟨space.stack, space.action.restrictGroup (yonedaGrp.map isogeny), space.isDM⟩ :
        AffineEquivariantDMStack k r)
      fixedStackPresentation.toOriginalOver
      component
  /-- A cotangent presentation of the component over the field. -/
  cotangent : RelativeDmCotangentPresentation (OnBase inclusion.stack).toBase

namespace EquivariantFixedComponentData







end EquivariantFixedComponentData

end HodgeAtoms
