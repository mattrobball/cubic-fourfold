module

public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.has_comparison
public import HodgeAtoms.Nodes.Concepts.coherent_fixed_component_contribution
public import HodgeAtoms.Nodes.Concepts.componentwise_truncated_virtual_class
public import HodgeAtoms.Nodes.Concepts.dm_action_realizes_coherent_action
public import HodgeAtoms.Nodes.Concepts.equivariant_perfect_obstruction_theory_public.EquivariantPerfectObstructionTheory
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.action_cells
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps_public.toOriginalOver
public import HodgeAtoms.Nodes.Concepts.fixed_component_localization_inclusion
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler
public import Mathlib.Data.Fintype.BigOperators
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_pushforward_public.localizedEquivariantChowPushforward
meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.AffineEquivariantDMStack
import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
import HodgeAtoms.Nodes.Concepts.localized_homogeneous_chow_class.api
import HodgeAtoms.Nodes.Concepts.stable_map_mixed_obstruction_theory_descent
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_torsor_comparison.torsor_atlas_trivialize
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.finite_of_closed
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.stable_closed
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.geometry
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.absolute_truncated
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.contribution_sum
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.virtual_class.api
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.realizes
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.stable_map
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.terms

/-!
# The virtual class of stable maps as the sum of the fixed-component contributions, in rank one
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped BigOperators MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "Base" k:max => (⟨schemeStack (Spec (CommRingCat.of k)),
  𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor⟩ :
    StackOver (Spec (CommRingCat.of k)))
local notation "Tor" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 1))
local notation "Spl" => splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin 1))
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- For a rank-one torus action, the virtual class is the sum of the pushforwards of any coherent
contributions of the components of the fixed stack. The closed immersion of evaluation is supplied separately. -/
theorem localizedClass_eq_sum_contributions_of_closed (X : AffineEquivariantDMStack ℂ 1)
    (act : DmStackGroupAction (G := (Tor).X) X.toStackOver.X X.toStackOver.toBase)
    (hact : DmActionRealizesCoherentAction (X := X.stack) act X.action)
    (actS : DmStackGroupAction (G := (Tor).X) (Base ℂ).X (Base ℂ).toBase)
    (hactS : actS.smul = groupSchemeActionProjectionPseudofunctor (Tor).X (Base ℂ))
    (m : EquivariantDmStackMorphism X.toStackOver.X (Base ℂ).X X.toStackOver.toBase (Base ℂ).toBase
      X.toStackOver.toBase act actS)
    (hFlat : Flat (Tor).X.hom)
    (E : EquivariantPerfectObstructionTheory (X := X.toStackOver) (Y := Base ℂ) m X.isDM.1
      (schemeStack_isDeligneMumford (Spec (CommRingCat.of ℂ))).isAlgebraicStack
      (groupSchemeActionProduct_isDeligneMumford Tor X.toStackOver X.isDM.1)
      (groupSchemeActionProduct_isDeligneMumford Tor (Base ℂ)
        (schemeStack_isDeligneMumford (Spec (CommRingCat.of ℂ)))).isAlgebraicStack hFlat)
    (hT : IsSplitTorusOver Tor) {r₁ r₀ : ℕ} (hr : E.underlying.HasRanks r₁ r₀) :
    letI := (torusReparametrizations_isFiltered hT).1
    ∀ R : ReparametrizedHomotopyFixedData X.stack X.action,
    Stack.IsClosedImmersion R.toOriginalOver.left →
    let s := TorusReparametrizations.ofIsogeny (𝟙 Tor) hT (TauCeti.GroupScheme.isIsogeny_id Tor)
    (∀ U : (Over (Spec (CommRingCat.of ℂ)))ᵒᵖ,
      (((stackUnderlying (Scheme.fppfTopology.over (Spec (CommRingCat.of ℂ)))).map
        (R.colimit.cocone.leg s)).app ⟨U⟩).toFunctor.IsEquivalence) →
    ∀ [Fintype (ConnectedComponents (StackPoints R.stackOver.X))]
      (I : ∀ c, FixedComponentLocalizationInclusion X R.toOriginalOver c)
      (actStrict : StrictSliceGroupAction Tor X.stack.val)
      (_ : HasStrictCoherentComparison X.stack X.action actStrict act)
      (x : ∀ c, LocalizedEquivariantChow (trivialEquivariantDMStack (I c).stack (I c).isDM 1))
      (_ : ∀ c, CoherentFixedComponentContribution 1 (I c).stack (I c).isDM X.stack rfl X.isDM.1
        (schemeStack_isDeligneMumford (Spec (CommRingCat.of ℂ))).isAlgebraicStack
        X.action actStrict act
        (groupSchemeActionProduct_isDeligneMumford Tor X.toStackOver X.isDM.1) (I c).equivariant
        E.underlying.presentation E.underlying.morphism E.sourceDescent.descentIso
        (trivialEquivariantDMStack (I c).stack (I c).isDM 1) (x c))
      (z : (equivariantChowTotalModule X : Type _))
      (_ : ComponentwiseTruncatedVirtualClass X Tor (𝟙 Tor) act E.underlying.presentation
        (E.underlying.morphism ≫ (DerivedCategory.TStructure.t.truncGEπ (-1)).app _)
        E.sourceDescent z),
      LocalizedEquivariantChow.tmul X 1 z =
        ∑ c, localizedEquivariantChowPushforward
          (trivialEquivariantDMStack (I c).stack (I c).isDM 1) X (I c).equivariant (I c).proper
          (x c) := by
  intro R hclosed s hs _
  have key := localizedClass_eq_sum_contributions_restrictId_of_closed X act hact actS hactS m hFlat E hT hr
    R hclosed hs
  have hA := CoherentGroupPresheafAction.restrictGroup_yonedaGrp_id Tor X.action
  generalize X.action.restrictGroup (yonedaGrp.map (𝟙 Tor)) = A at hA key
  subst hA
  exact key


/-- For a rank-one torus acting on the stack of stable maps, the localized virtual class of an
equivariant obstruction theory is the sum of the pushforwards of any coherent contributions of the
components of the fixed stack. -/
theorem stableMapVirtualClass_eq_sum_contributions
    (Y : SmoothProjectiveComplexVariety)
    [ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X Y.over]
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let S := Spec (CommRingCat.of ℂ)
    let T := TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
    let hT : IsSplitTorusOver T := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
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
      let v := (r₀ : ℤ) - r₁
      let q := stackActionQuotientForget T X.stack X.action
      let D := absoluteEdidinGrahamMixedSpaces q
      ∀ (A : EdidinGrahamCompatibleObstructionTheories D (X.comparisons v) 0 r₁ r₀)
        (H : EdidinGrahamVirtualConeHypotheses A), IsAbsoluteMixedObstructionDescent X E A →
        let virtualClass := localizedEquivariantVirtualFundamentalClass X
          (show v = 0 + (r₀ : ℤ) - r₁ by simp [v]) A H
        let C := ConnectedComponents (StackPoints R.stackOver.X)
        let term (c : C) (I : FixedComponentLocalizationInclusion X R.toOriginalOver c) (F : AffineEquivariantDMStack ℂ 1) :=
          let U := I.stack
          let actStrict := degreeStableMapStrictSliceAction Y T hT n β
          fun x : LocalizedEquivariantChow F =>
            CoherentFixedComponentContribution 1 U I.isDM X.stack rfl X.isDM.1 hS
              X.action actStrict act hGX I.equivariant
              E.underlying.presentation E.underlying.morphism E.sourceDescent.descentIso F x
    ∀ [Fintype C] (I : ∀ c : C, FixedComponentLocalizationInclusion X R.toOriginalOver c),
    let F := fun c => (⟨(I c).stack, trivialCoherentAction (yonedaGrp.obj T) (I c).stack.val,
      (I c).isDM⟩ : AffineEquivariantDMStack ℂ 1)
    ∀ x : ∀ c, LocalizedEquivariantChow (F c), (∀ c, term c (I c) (F c) (x c)) →
      Nonempty (GeometricPoint X.toStackOver.X) →
      virtualClass = ∑ c, localizedEquivariantChowPushforward (F c) X (I c).equivariant
        (I c).proper (x c) := by
  intro S T hT X M act base hS hGX hGS R s hs actS hactS m E r₁ r₀ hr v q D A H hA virtualClass C
    term _ I F x hx hpt
  have := (torusReparametrizations_isFiltered hT).1
  obtain ⟨z, hz, hv⟩ := exists_localizedVirtualClass_eq X hpt
    (show v = 0 + (r₀ : ℤ) - r₁ by simp [v]) A H
  have hsum := localizedClass_eq_sum_contributions_of_closed X act
    (stableMapPostcomposition_realizesCoherentAction Y 1 hT n β) actS hactS m inferInstance E hT hr
    R (stableMapFixedStack_closedImmersion 1 Y n β R) hs I (degreeStableMapStrictSliceAction Y T hT n β) (stableMap_strictCoherentComparison 1 Y n β)
    x hx _
    (componentwiseTruncatedVirtualClass_of_absolute X act
      (stableMapPostcomposition_realizesCoherentAction Y 1 hT n β) actS m E r₁ r₀ A H hA z hz)
  exact hv.trans ((localizedHomogeneousChowClass_eq X v z).trans hsum)

/-- For a rank-one torus acting on the stack of stable maps, every equivariant obstruction theory of
constant ranks has a mixed descent, the components of the fixed stack are finite in number and have
coherent contributions, and the localized virtual class is the sum of their pushforwards. -/
theorem exists_stableMapVirtualClass_eq_sum_contributions
    (Y : SmoothProjectiveComplexVariety)
    [ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X Y.over]
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let S := Spec (CommRingCat.of ℂ)
    let T := TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
    let hT : IsSplitTorusOver T := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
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
      let v := (r₀ : ℤ) - r₁
      let q := stackActionQuotientForget T X.stack X.action
      let D := absoluteEdidinGrahamMixedSpaces q
      Nonempty (GeometricPoint X.toStackOver.X) →
      ∃ (A : EdidinGrahamCompatibleObstructionTheories D (X.comparisons v) 0 r₁ r₀)
        (H : EdidinGrahamVirtualConeHypotheses A), IsAbsoluteMixedObstructionDescent X E A ∧
        ∃ (_ : Fintype (ConnectedComponents (StackPoints R.stackOver.X)))
          (I : ∀ c, FixedComponentLocalizationInclusion X R.toOriginalOver c)
          (x : ∀ c, LocalizedEquivariantChow (trivialEquivariantDMStack (I c).stack (I c).isDM 1)),
          (∀ c, CoherentFixedComponentContribution 1 (I c).stack (I c).isDM X.stack rfl X.isDM.1 hS
            X.action (degreeStableMapStrictSliceAction Y T hT n β) act hGX (I c).equivariant
            E.underlying.presentation E.underlying.morphism E.sourceDescent.descentIso
            (trivialEquivariantDMStack (I c).stack (I c).isDM 1) (x c)) ∧
          localizedEquivariantVirtualFundamentalClass X
              (show v = 0 + (r₀ : ℤ) - r₁ by simp [v]) A H =
            ∑ c, localizedEquivariantChowPushforward
              (trivialEquivariantDMStack (I c).stack (I c).isDM 1) X (I c).equivariant
              (I c).proper (x c) := by
  intro S T hT X M act base hS hGX hGS R s hs actS hactS m E r₁ r₀ hr v q D hpt
  have := (torusReparametrizations_isFiltered hT).1
  have : Smooth T.X.hom := splitTorus_smooth (k := ℂ) 1
  have hid : CategoryTheory.Mod.scalarRestriction (𝟙 T : T ⟶ T).hom.hom Y.over =
      (inferInstance : ModObj T.X Y.over) := by
    apply CategoryTheory.ModObj.ext
    change (CategoryTheory.Mod.scalarRestriction (𝟙 T.X) Y.over).smul = _
    rw [CategoryTheory.Mod.scalarRestriction_smul,
      MonoidalCategory.MonoidalLeftAction.id_actionHomLeft, Category.id_comp]
  have hd := stableMapMixedObstructionTheoryDescent Y T hT 1 (𝟙 T) n β
  dsimp only at hd
  rw [hid] at hd
  obtain ⟨A, H, hA, -⟩ := hd actS hactS m E r₁ r₀ hr v
  have hfin := finite_reparametrizedFixedComponents_of_closed X R
    (stableMapFixedStack_closedImmersion 1 Y n β R)
  let := Fintype.ofFinite (ConnectedComponents (StackPoints R.stackOver.X))
  obtain ⟨I, -, -⟩ := stableMapFixedComponentGeometry 1 Y n β R hs
  have hex := fun d => stableMapFixedContributionExists 1 Y n β R hs actS hactS m E r₁ r₀ hr d (I d)
  choose x hx using hex
  exact ⟨A, H, hA, inferInstance, I, x, hx,
    stableMapVirtualClass_eq_sum_contributions Y n β R hs actS hactS m E r₁ r₀ hr A H hA I x hx hpt⟩

end HodgeAtoms
