module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_action_realizes_coherent_action
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.groupSchemeActionTriple_isDeligneMumford
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_equivariant_inclusion
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory_public.dmTruncation
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps_public.toOriginalOver
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import Hironaka.AnalyticSpace.KSpace
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.CategoryTheory.Limits.Shapes.SingleObj
public import Mathlib.Topology.Category.TopCat.Monoidal
public import Mathlib.Topology.ContinuousMap.Compact

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false


set_option quotPrecheck false in
local notation "Base" k:max => (⟨schemeStack (Spec (CommRingCat.of k)),
  𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor⟩ :
    StackOver (Spec (CommRingCat.of k)))


/-- An equivariant perfect obstruction theory for the action of a rank-one split torus on a
separated finite-type Deligne–Mumford stack over a field, a stabilizing isogeny for the
reparametrized fixed stack, and the inclusion of the reparametrized fixed stack. -/
@[blueprint "torus_obstruction_fixed_data"]
structure TorusObstructionFixedData (k : Type u) [Field k] where
  /-- The split torus `T`. -/
  torus : {T : Grp (Over (Spec (CommRingCat.of k))) // IsSplitTorusOver T}
  /-- The structure map of `T` is flat. -/
  flat : Flat torus.val.X.hom
  /-- The separated finite-type Deligne–Mumford stack `X` with its coherent action. -/
  space : EquivariantDMStack (Spec (CommRingCat.of k)) torus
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
  /-- The equivariant perfect obstruction theory `φ : E ⟶ τ^{≥-1} L_{X/k}`. -/
  theory : TruncatedEquivariantObstructionTheory (X := space.toStackOver) (Y := Base k)
    structureMap space.isDM.1
    (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack
    (groupSchemeActionProduct_isDeligneMumford torus.val space.toStackOver space.isDM.1)
    (groupSchemeActionProduct_isDeligneMumford torus.val (Base k)
      (schemeStack_isDeligneMumford (Spec (CommRingCat.of k)))).isAlgebraicStack flat
    (groupSchemeActionTriple_isDeligneMumford torus.val space.toStackOver space.isDM.1)
  /-- The isogeny `ρ : T' ⟶ T` from the rank-one split torus, in coordinates. -/
  isogeny : TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)) ⟶ torus.val
  isIsogeny : TauCeti.GroupScheme.IsIsogeny isogeny
  /-- A pointwise bicolimit presentation and its forgetful morphism. -/
  fixedPresentation :
    @ReparametrizedHomotopyFixedData _ _ (torusReparametrizations_isFiltered torus.property).1 space.stack space.action
  /-- The isogeny stabilizes the fixed stack. -/
  stabilizes :
    letI := (torusReparametrizations_isFiltered torus.property).1
    let s := TorusReparametrizations.ofIsogeny isogeny
      ⟨ULift.{u} (Fin 1), inferInstance,
        ⟨(splitTorusOverSpecIso k (ULift.{u} (Fin 1))).symm⟩⟩ isIsogeny
    ∀ U : (Over (Spec (CommRingCat.of k)))ᵒᵖ,
      (((stackUnderlying (Scheme.fppfTopology.over (Spec (CommRingCat.of k)))).map
        (fixedPresentation.colimit.cocone.leg s)).app ⟨U⟩).toFunctor.IsEquivalence
  /-- The inclusion `i : F ⟶ X` of the reparametrized fixed stack, where `T'` acts trivially on
  `F` and through `ρ` on `X`. -/
  inclusion :
    letI := (torusReparametrizations_isFiltered torus.property).1
    FixedStackEquivariantInclusion
      (⟨space.stack, space.action.restrictGroup (yonedaGrp.map isogeny), space.isDM⟩ :
        AffineEquivariantDMStack k 1)
      fixedPresentation.toOriginalOver

namespace TorusObstructionFixedData












end TorusObstructionFixedData

end HodgeAtoms
