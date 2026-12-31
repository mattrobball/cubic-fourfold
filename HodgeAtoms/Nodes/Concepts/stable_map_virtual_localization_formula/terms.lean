module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula
public import HodgeAtoms.Nodes.Concepts.fixed_component_localization_inclusion
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_pushforward_public.localizedEquivariantChowPushforward
public import Mathlib.Data.Fintype.BigOperators
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.fixed.contribution
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.realizes
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.stable_map

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped BigOperators MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- For each constant-rank equivariant absolute obstruction theory and each fixed
component localization inclusion there exists a coherent contribution in localized
equivariant Chow of that component, with the fixing cells of that inclusion. -/
theorem stableMapFixedContributionExists
    (r : ℕ) (Y : SmoothProjectiveComplexVariety)
    [ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))).X Y.over]
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let S := Spec (CommRingCat.of ℂ)
    let T := TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
    let hT : IsSplitTorusOver T := ⟨ULift (Fin r), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    let M := X.toStackOver
    let act := (torusStableMapPostcompositionAction Y T hT n β).descendedAction
    let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let hS := (schemeStack_isDeligneMumford S).isAlgebraicStack
    let hGX := groupSchemeActionProduct_isDeligneMumford T M X.isDM.1
    let hGS := (groupSchemeActionProduct_isDeligneMumford T base (schemeStack_isDeligneMumford S)).isAlgebraicStack
    letI := (torusReparametrizations_isFiltered hT).1
    ∀ R : ReparametrizedHomotopyFixedData X.stack X.action,
    let s := TorusReparametrizations.ofIsogeny (𝟙 T) hT (TauCeti.GroupScheme.isIsogeny_id T)
    (∀ U : (Over S)ᵒᵖ, (((stackUnderlying (Scheme.fppfTopology.over S)).map
      (R.colimit.cocone.leg s)).app ⟨U⟩).toFunctor.IsEquivalence) →
    ∀ (actS : DmStackGroupAction (G := T.X) base.X base.toBase)
      (_ : actS.smul = groupSchemeActionProjectionPseudofunctor T.X base)
      (m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act actS)
      (E : EquivariantPerfectObstructionTheory (X := M) (Y := base) m X.isDM.1 hS hGX hGS (inferInstance : Flat T.X.hom))
      (r₁ r₀ : ℕ), E.underlying.HasRanks r₁ r₀ →
        let C := ConnectedComponents (StackPoints R.stackOver.X)
        let term (c : C) (I : FixedComponentLocalizationInclusion X R.toOriginalOver c) (F : AffineEquivariantDMStack ℂ r) :=
          let U := I.stack
          let actStrict := degreeStableMapStrictSliceAction Y T hT n β
          fun x : LocalizedEquivariantChow F =>
            CoherentFixedComponentContribution r U I.isDM X.stack rfl X.isDM.1 hS
              X.action actStrict act hGX I.equivariant
              E.underlying.presentation E.underlying.morphism E.sourceDescent.descentIso F x
    ∀ (c : C) (I : FixedComponentLocalizationInclusion X R.toOriginalOver c),
    let F : AffineEquivariantDMStack ℂ r :=
      ⟨I.stack, trivialCoherentAction (yonedaGrp.obj T) I.stack.val, I.isDM⟩
    ∃ x, term c I F x := by
  intro S T hT X M act base hS hGX hGS R s hs actS hactS m E r₁ r₀ _ C term c I F
  exact exists_coherentContribution X act
    (stableMapPostcomposition_realizesCoherentAction Y r hT n β) actS hactS m inferInstance E hT R hs c I
    (degreeStableMapStrictSliceAction Y T hT n β) (stableMap_strictCoherentComparison r Y n β)

end HodgeAtoms
