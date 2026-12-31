module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.has_comparison
public import HodgeAtoms.Nodes.Concepts.coherent_fixed_component_contribution
public import HodgeAtoms.Nodes.Concepts.equivariant_fixed_component_data
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.action_cells
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.fixed.identity_term
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.contribution

/-!
# The coherent contribution of a fixed component

For a split-torus action on a separated Deligne–Mumford stack of finite type over a field and an
equivariant perfect obstruction theory, a component of the reparametrized fixed stack has a
coherent contribution, as soon as its inclusion has coherent cells.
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

include hact hactS in
/-- The coherent contribution for the action restricted along the identity of the torus. -/
theorem exists_coherentContribution_restrictId (hT : IsSplitTorusOver T(k,r)) :
    letI := (torusReparametrizations_isFiltered hT).1
    ∀ R : ReparametrizedHomotopyFixedData X.stack X.action,
    let s := TorusReparametrizations.ofIsogeny (𝟙 T(k,r)) hT (TauCeti.GroupScheme.isIsogeny_id T(k,r))
    (∀ U : (Over (Spec (CommRingCat.of k)))ᵒᵖ,
      (((stackUnderlying (Scheme.fppfTopology.over (Spec (CommRingCat.of k)))).map
        (R.colimit.cocone.leg s)).app ⟨U⟩).toFunctor.IsEquivalence) →
    ∀ (c : ConnectedComponents (StackPoints R.stackOver.X))
      (I : FixedComponentLocalizationInclusion
        (⟨X.stack, X.action.restrictGroup (yonedaGrp.map (𝟙 T(k,r))), X.isDM⟩ :
          AffineEquivariantDMStack k r) R.toOriginalOver c)
      (actStrict : StrictSliceGroupAction T(k,r) X.stack.val)
      (_ : HasStrictCoherentComparison X.stack (X.action.restrictGroup (yonedaGrp.map (𝟙 T(k,r))))
        actStrict act),
    ∃ x, CoherentFixedComponentContribution r I.stack I.isDM X.stack rfl X.isDM.1
      (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack
      (X.action.restrictGroup (yonedaGrp.map (𝟙 T(k,r)))) actStrict act
      (groupSchemeActionProduct_isDeligneMumford T(k,r) X.toStackOver X.isDM.1) I.equivariant
      E.underlying.presentation E.underlying.morphism E.sourceDescent.descentIso
      (trivialEquivariantDMStack I.stack I.isDM r) x := by
  intro R s hs c I actStrict hcmp
  obtain ⟨θ, hθ, hcells⟩ := (hasStrictCoherentComparison_iff _ _ _ _).mp hcmp
  have hC := hcells G(k,r) (splitTorusOverSpecIso k (ULift.{0} (Fin r))).hom.hom.hom inferInstance
    I.stack I.equivariant
  have := (torusReparametrizations_isFiltered hT).1
  exact exists_coherentContribution_of_term r I.stack I.isDM X.stack X.isDM.1 _
    (X.action.restrictGroup (yonedaGrp.map (𝟙 T(k,r)))) actStrict act _
    E.linearization.hTriple I.equivariant E.underlying.presentation E.underlying.morphism
    E.sourceDescent _ θ hθ hC fun desc hd =>
      exists_absoluteTerm_restrictId X act hact actS hactS m hFlat E hT R hs c I θ hC desc hd

include hact hactS in
/-- The coherent contribution of a component of the fixed stack exists as soon as the actions have a
strict-to-coherent comparison with change-of-groups cells. -/
theorem exists_coherentContribution (hT : IsSplitTorusOver T(k,r)) :
    letI := (torusReparametrizations_isFiltered hT).1
    ∀ R : ReparametrizedHomotopyFixedData X.stack X.action,
    let s := TorusReparametrizations.ofIsogeny (𝟙 T(k,r)) hT (TauCeti.GroupScheme.isIsogeny_id T(k,r))
    (∀ U : (Over (Spec (CommRingCat.of k)))ᵒᵖ,
      (((stackUnderlying (Scheme.fppfTopology.over (Spec (CommRingCat.of k)))).map
        (R.colimit.cocone.leg s)).app ⟨U⟩).toFunctor.IsEquivalence) →
    ∀ (c : ConnectedComponents (StackPoints R.stackOver.X))
      (I : FixedComponentLocalizationInclusion
        X R.toOriginalOver c)
      (actStrict : StrictSliceGroupAction T(k,r) X.stack.val)
      (_ : HasStrictCoherentComparison X.stack X.action
        actStrict act),
    ∃ x, CoherentFixedComponentContribution r I.stack I.isDM X.stack rfl X.isDM.1
      (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack
      X.action actStrict act
      (groupSchemeActionProduct_isDeligneMumford T(k,r) X.toStackOver X.isDM.1) I.equivariant
      E.underlying.presentation E.underlying.morphism E.sourceDescent.descentIso
      (trivialEquivariantDMStack I.stack I.isDM r) x := by
  intro R s hs c
  have key := exists_coherentContribution_restrictId X act hact actS hactS m hFlat E hT R hs c
  have hA := CoherentGroupPresheafAction.restrictGroup_yonedaGrp_id T(k,r) X.action
  generalize X.action.restrictGroup (yonedaGrp.map (𝟙 T(k,r))) = A at hA key
  subst hA
  exact key

end

end HodgeAtoms
