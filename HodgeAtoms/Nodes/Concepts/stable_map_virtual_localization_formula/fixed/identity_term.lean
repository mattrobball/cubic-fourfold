module

public import HodgeAtoms.Nodes.Concepts.absolute_restricted_virtual_localization_term
public import HodgeAtoms.Nodes.Concepts.equivariant_fixed_component_data
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.action_cells
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.changed_descent
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler
import HodgeAtoms.Nodes.Concepts.equivariant_fixed_component_data_public.coordinateIsogeny.api
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.fixed.change_group_term
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.fixed.coherent_differentials
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.fixed.conormal_moving
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.cotangent
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_pairing_localization_formula.separated_diagonal
import Mathlib.AlgebraicGeometry.Noetherian

/-!
# The absolute term of a fixed component for the identity of the torus

The component of the fixed stack with the equivariant obstruction theory is a set of fixed component
data whose isogeny is the identity. Its absolute localization term exists as soon as the inclusion
has coherent cells along the coordinates of the torus.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "Base" k:max => (⟨schemeStack (Spec (CommRingCat.of k)),
  𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor⟩ :
    StackOver (Spec (CommRingCat.of k)))
local notation "T(" k "," r ")" => TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))
local notation "G(" k "," r ")" => splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- A stack of finite type over a field has an atlas locally of finite presentation. -/
theorem exists_atlas_locallyOfFinitePresentation {k : Type} [Field k]
    (M : StackOver (Spec (CommRingCat.of k))) (hM : IsSeparatedDMFiniteType M) :
    ∃ U : SmoothAtlas M.X.toSchPseudofunctor, LocallyOfFinitePresentation (M.atlasStr U) := by
  obtain ⟨_, U, _, ht⟩ := (dmFiniteTypeProperStacks_isFiniteTypeStack_iff M).mp hM.2.2
  exact ⟨U, LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr ht⟩

section

variable {k : Type} [Field k] {r : ℕ} (X : AffineEquivariantDMStack k r)
  (act : DmStackGroupAction (G := (T(k,r)).X) X.toStackOver.X X.toStackOver.toBase)
  (hact : DmActionRealizesCoherentAction (X := X.stack) act X.action)
  (actS : DmStackGroupAction (G := (T(k,r)).X) (Base k).X (Base k).toBase)
  (hactS : actS.smul = groupSchemeActionProjectionPseudofunctor (T(k,r)).X (Base k))
  (m : EquivariantDmStackMorphism X.toStackOver.X (Base k).X X.toStackOver.toBase (Base k).toBase
    X.toStackOver.toBase act actS)
  (hFlat : Flat (T(k,r)).X.hom)
  (E : EquivariantPerfectObstructionTheory (X := X.toStackOver) (Y := Base k) m X.isDM.1
    (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack
    (groupSchemeActionProduct_isDeligneMumford T(k,r) X.toStackOver X.isDM.1)
    (groupSchemeActionProduct_isDeligneMumford T(k,r) (Base k)
      (schemeStack_isDeligneMumford (Spec (CommRingCat.of k)))).isAlgebraicStack hFlat)

/-- The fixed component data of a component of the fixed stack, for the identity of the torus. -/
noncomputable def identityComponentData (hT : IsSplitTorusOver T(k,r))
    [IsFiltered (TorusReparametrizations T(k,r))]
    (R : ReparametrizedHomotopyFixedData X.stack X.action)
    (hs : ∀ U : (Over (Spec (CommRingCat.of k)))ᵒᵖ,
      (((stackUnderlying (Scheme.fppfTopology.over (Spec (CommRingCat.of k)))).map
        (R.colimit.cocone.leg (TorusReparametrizations.ofIsogeny (𝟙 T(k,r)) hT
          (TauCeti.GroupScheme.isIsogeny_id T(k,r))))).app ⟨U⟩).toFunctor.IsEquivalence)
    (c : ConnectedComponents (StackPoints R.stackOver.X))
    (I : FixedComponentLocalizationInclusion
      (⟨X.stack, X.action.restrictGroup (yonedaGrp.map (𝟙 T(k,r))), X.isDM⟩ :
        AffineEquivariantDMStack k r) R.toOriginalOver c)
    (P : RelativeDmCotangentPresentation (OnBase I.stack).toBase) :
    EquivariantFixedComponentData k r where
  torus := ⟨T(k,r), hT⟩
  flat := hFlat
  space := X
  diagonal := isSeparatedDMFiniteType_diagonal X.isDM.1 X.isDM.2.1
  finitePresentation := exists_atlas_locallyOfFinitePresentation X.toStackOver X.isDM
  action := act
  realizes := hact
  baseAction := actS
  baseAction_trivial := hactS
  structureMap := m
  theory := E
  isogeny := 𝟙 T(k,r)
  isIsogeny := TauCeti.GroupScheme.isIsogeny_id T(k,r)
  fixedStackPresentation := R
  stabilizes := hs
  component := c
  inclusion := I
  cotangent := P

include hact hactS in
/-- If the inclusion of the component has coherent cells along the coordinates of the torus, then
every restricted descent has an absolute localization term. -/
theorem exists_absoluteTerm_restrictId (hT : IsSplitTorusOver T(k,r))
    [IsFiltered (TorusReparametrizations T(k,r))]
    (R : ReparametrizedHomotopyFixedData X.stack X.action)
    (hs : ∀ U : (Over (Spec (CommRingCat.of k)))ᵒᵖ,
      (((stackUnderlying (Scheme.fppfTopology.over (Spec (CommRingCat.of k)))).map
        (R.colimit.cocone.leg (TorusReparametrizations.ofIsogeny (𝟙 T(k,r)) hT
          (TauCeti.GroupScheme.isIsogeny_id T(k,r))))).app ⟨U⟩).toFunctor.IsEquivalence)
    (c : ConnectedComponents (StackPoints R.stackOver.X))
    (I : FixedComponentLocalizationInclusion
      (⟨X.stack, X.action.restrictGroup (yonedaGrp.map (𝟙 T(k,r))), X.isDM⟩ :
        AffineEquivariantDMStack k r) R.toOriginalOver c)
    (θ : Cell((groupSchemeActionProduct (T(k,r)).X X.toStackOver).X, X.toStackOver.X;
      (coherentActionMorphism (X := X.stack)
        (X.action.restrictGroup (yonedaGrp.map (𝟙 T(k,r))))).left, act.smul))
    (hC : HasChangeGroupCells (G := G(k,r)) (splitTorusOverSpecIso k (ULift.{0} (Fin r))).hom.hom.hom
      (coherentActionUnderlyingMap T(k,r) I.stack
        (trivialCoherentAction (yonedaGrp.obj T(k,r)) I.stack.val) X.stack
        (X.action.restrictGroup (yonedaGrp.map (𝟙 T(k,r)))) I.equivariant) act
      (coherentFixingCell T(k,r) I.stack X.stack
        (X.action.restrictGroup (yonedaGrp.map (𝟙 T(k,r)))) I.equivariant) θ)
    (desc : EquivariantActionGroupoidDescent (Spec (CommRingCat.of k)) (G(k,r)).X I.isDM.1
      (trivialDmStackGroupAction (G(k,r)) I.stack)
      ((dmStackDerivedPullback (coherentActionUnderlyingMap (T(k,r)) I.stack
        (trivialCoherentAction (yonedaGrp.obj (T(k,r))) I.stack.val) X.stack
        (X.action.restrictGroup (yonedaGrp.map (𝟙 T(k,r)))) I.equivariant).left X.isDM.1
          I.isDM.1).obj (DerivedCategory.Q.obj E.underlying.resolution))
      (groupSchemeActionProduct_isDeligneMumford (G(k,r)) (OnBase I.stack) I.isDM.1)
      (smallEtaleHasDerivedCategory _)
      (groupSchemeActionTriple_isDeligneMumford (G(k,r)) (OnBase I.stack) I.isDM.1)
      (smallEtaleHasDerivedCategory _))
    (hd : IsChangeGroupDescent (G := G(k,r)) (splitTorusOverSpecIso k (ULift.{0} (Fin r))).hom.hom.hom
      I.stack X.stack
      (coherentActionUnderlyingMap (T(k,r)) I.stack
        (trivialCoherentAction (yonedaGrp.obj (T(k,r))) I.stack.val) X.stack
        (X.action.restrictGroup (yonedaGrp.map (𝟙 T(k,r)))) I.equivariant) act
      (coherentFixingCell (T(k,r)) I.stack X.stack
        (X.action.restrictGroup (yonedaGrp.map (𝟙 T(k,r)))) I.equivariant) θ X.isDM.1 I.isDM.1
      (groupSchemeActionProduct_isDeligneMumford T(k,r) X.toStackOver X.isDM.1)
      (groupSchemeActionProduct_isDeligneMumford (G(k,r)) (OnBase I.stack) I.isDM.1)
      (DerivedCategory.Q.obj E.underlying.resolution)
      E.sourceDescent.descentIso desc.descentIso) :
    ∃ x, AbsoluteRestrictedVirtualLocalizationTerm r I.stack I.isDM X.isDM.1
      (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack
      (coherentActionUnderlyingMap (T(k,r)) I.stack
        (trivialCoherentAction (yonedaGrp.obj (T(k,r))) I.stack.val) X.stack
        (X.action.restrictGroup (yonedaGrp.map (𝟙 T(k,r)))) I.equivariant)
      E.underlying.presentation E.underlying.morphism desc
      (trivialEquivariantDMStack I.stack I.isDM r) x := by
  obtain ⟨P⟩ := nonempty_relativeDmCotangentPresentation (OnBase I.stack) I.isDM.1
  let D := identityComponentData X act hact actS hactS m hFlat E hT R hs c I P
  have hρ : D.coordinateIsogeny =
      schemeStackMap (splitTorusOverSpecIso k (ULift.{0} (Fin r))).hom.hom.hom.left :=
    (EquivariantFixedComponentData.coordinateIsogeny_eq_schemeStackMap D).trans
      (congrArg (fun z : G(k,r) ⟶ T(k,r) => schemeStackMap z.hom.hom.left) (Category.comp_id _))
  have hGX := groupSchemeActionProduct_isDeligneMumford G(k,r) X.toStackOver X.isDM.1
  obtain ⟨L, hn⟩ := exists_linearization_of_coherent r
    (splitTorusOverSpecIso k (ULift.{0} (Fin r))).hom I.stack X.stack
    (X.action.restrictGroup (yonedaGrp.map (𝟙 T(k,r)))) I.equivariant I.isDM.1 X.isDM.1
    (groupSchemeActionProduct_isDeligneMumford G(k,r) (OnBase I.stack) I.isDM.1) hGX
    (groupSchemeActionProduct_isDeligneMumford T(k,r) X.toStackOver X.isDM.1)
    (groupSchemeActionTriple_isDeligneMumford G(k,r) (OnBase I.stack) I.isDM.1) θ I.closed
    (fun e' v' => D.exists_conormal_moving I.closed hGX e' v')
  exact D.exists_absoluteTerm_of_changeGroupCells
    (splitTorusOverSpecIso k (ULift.{0} (Fin r))).hom.hom.hom hρ
    (coherentFixingCell T(k,r) I.stack X.stack
      (X.action.restrictGroup (yonedaGrp.map (𝟙 T(k,r)))) I.equivariant) θ hC desc
    (D.changeGroupSquares_isRestrictedDescent _ hρ _ θ desc hd) I.closed L
    (D.changeGroupSquares_isRestrictedDifferentials _ hρ _ θ L.linearization hn)

end

end HodgeAtoms
