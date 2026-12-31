module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.splits_at_good_pairs
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.restricted_truncated_family
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rankwise_top_chern_cap
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_obstruction_arrow
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_descended_moving_coefficient
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus
public import HodgeAtoms.Nodes.«def».stack_layer.stack_connected_component_inclusion.api

import HodgeAtoms.Nodes.«def».chow.virtual_localization.splits_at_good_pairs.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.restricted_truncated_family.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.exists_frame.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.restricted_descent
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.restriction
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.stage_splitting.equivariant_lift
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.stage_splitting.stage_base.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.stage_splitting.component_splitting.along
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.stage_splitting.closed_factor
import HodgeAtoms.Nodes.«def».chow.mixed_quotient_map_composition
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.truncated_theory
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stack_connected_component_chow_decomposition.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.stage_splitting.frames

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans DirectSum

namespace HodgeAtoms

set_option autoImplicit false
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option cleanup.letToHave false

variable {k : Type} [Field k] {D : TorusObstructionFixedData k} (R : MovingBundleResolution D)

local notation "Gmₛ" => TauCeti.SplitTorus.groupScheme k (ULift (Fin 1))
local notation "Tₛ" => splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin 1))
local notation "Fₛ" => (D.fixed.toStackOver)
local notation "hFₛ" => (D.inclusion.isDM.1)
local notation "Wₛ" => (R.moving.weights)
local notation "aₛ" => (trivialDmStackGroupAction Tₛ D.inclusion.stack)

local notation "qMap" X:max => stackActionQuotientForget Gmₛ (X).stack (X).action
local notation "bMap" X:max => (absoluteEdidinGrahamMixedSpaces (qMap X)).baseAction

attribute [local irreducible] StackOver.ofSlice stackActionQuotientForget stackActionQuotient
  dmStackDerivedPullback StackOver.twoFibreProduct coherentActionUnderlyingMap
/-- **The restricted obstruction theory splits at every good pair.** Let `Y` be a component of the
fixed stack, mapping to the component `Z` of the ambient stack. At a good pair, the restriction to
the mixed space of `Y` of the theory of `Z` is the sum of the theory of `Y`, which comes from the
part of weight zero, and the two-term complex of the moving bundles `N₁^∨ ⟶ N₀^∨`, on which the
arrow to the cotangent complex vanishes. -/
theorem exists_stage_splitting
    (N₀ N₁ : StackFiniteLocallyFreeModule (stackActionQuotient
      (TauCeti.SplitTorus.groupScheme k (ULift (Fin 1))) D.fixed.stack D.fixed.action).X)
    (hN₀ : IsDescendedMovingCoefficient R 0 N₀) (hN₁ : IsDescendedMovingCoefficient R (-1) N₁) :
  ∀ (C : RelativeDmCotangentPresentation (Fₛ).toBase)
    (d : EquivariantActionGroupoidDescent (Spec (CommRingCat.of k)) (Tₛ).X hFₛ aₛ ((Wₛ).summand 1)
      (groupSchemeActionProduct_isDeligneMumford Tₛ Fₛ hFₛ) (smallEtaleHasDerivedCategory _)
      (groupSchemeActionTriple_isDeligneMumford Tₛ Fₛ hFₛ) (smallEtaleHasDerivedCategory _)),
    IsEquivariantDerivedHom hFₛ aₛ d R.moving.descent ((Wₛ).split 1).i →
    ∀ (Y : AffineEquivariantDMStack k 1) (b : Y.action.action ⟶ D.fixed.action.action)
      (c : ConnectedComponents (StackPoints D.fixed.toStackOver.X))
      (hb : IsStackConnectedComponentInclusion
        (coherentActionUnderlyingMap Gmₛ Y.stack Y.action D.fixed.stack D.fixed.action b).left c)
      (Z : AffineEquivariantDMStack k 1) (g : Z.action.action ⟶ D.ambient.action.action)
      (c' : ConnectedComponents (StackPoints D.ambient.toStackOver.X))
      (_ : IsStackConnectedComponentInclusion
        (coherentActionUnderlyingMap Gmₛ Z.stack Z.action D.ambient.stack D.ambient.action g).left c')
      (_ : Set.range (stackPointsMap (coherentActionUnderlyingMap Gmₛ Y.stack
          Y.action D.ambient.stack D.ambient.action (b ≫ D.equivariantInclusion)).left) ⊆
        Set.range (stackPointsMap (coherentActionUnderlyingMap Gmₛ Z.stack
          Z.action D.ambient.stack D.ambient.action g).left))
      (y₁ y₀ : ℕ) (jY : ℤ)
      (B : EdidinGrahamCompatibleObstructionTheories (absoluteEdidinGrahamMixedSpaces
        (stackActionQuotientForget Gmₛ Y.stack Y.action)) (Y.comparisons jY) 0 y₁ y₀)
      (_ : IsRestrictedTruncatedFamily D.fixed Tₛ
        (splitTorusOverSpecIso k (ULift (Fin 1))).inv aₛ C (fixedObstructionArrow R C) d Y b B)
      (x₁ x₀ : ℕ) (jZ : ℤ)
      (A : EdidinGrahamCompatibleObstructionTheories (absoluteEdidinGrahamMixedSpaces
        (stackActionQuotientForget Gmₛ Z.stack Z.action)) (Z.comparisons jZ) 0 x₁ x₀)
      (_ : IsRestrictedTruncatedFamily D.ambient D.torus.val D.isogeny D.action
        D.theory.presentation D.theory.phi D.theory.descent Z g A),
      SplitsAtGoodPairs (b ≫ D.equivariantInclusion) g
        (stackFiniteLocallyFree_pullback (equivariantQuotientMap Y D.fixed b) N₀)
        (stackFiniteLocallyFree_pullback (equivariantQuotientMap Y D.fixed b) N₁) A B := by
  intro C d hd Y b c hb Z g c' hg hrange y₁ y₀ jY B hB x₁ x₀ jZ A hA
  refine (splitsAtGoodPairs_iff ..).mpr ?_
  intro a hcodim
  refine Exists.elim ((isRestrictedTruncatedFamily_iff ..).mp hB) ?_
  intro actY haux
  refine Exists.elim (haux) ?_
  intro hactY haux
  refine Exists.elim (haux) ?_
  intro CY haux
  refine Exists.elim (haux) ?_
  intro cellY haux
  refine Exists.elim (haux) ?_
  intro dY haux
  have hdY := haux.1
  have hBf := haux.2
  refine Exists.elim ((isRestrictedTruncatedFamily_iff ..).mp hA) ?_
  intro actZ haux
  refine Exists.elim (haux) ?_
  intro hactZ haux
  refine Exists.elim (haux) ?_
  intro CZ haux
  refine Exists.elim (haux) ?_
  intro cellZ haux
  refine Exists.elim (haux) ?_
  intro dZ haux
  have hdZ := haux.1
  have hAf := haux.2
  have hbc := isStackConnectedComponentInclusion_isClosedImmersion hb
  have hgc := isStackConnectedComponentInclusion_isClosedImmersion hg
  -- the map of `Y` to `Z`
  refine Exists.elim (exists_equivariant_lift_of_range (b ≫ D.equivariantInclusion) g
    (isStackConnectedComponentInclusion_open hg) hrange) ?_
  intro w haux
  refine Nonempty.elim (haux) ?_
  intro cw
  have hw : IsClosedImmersion (coherentActionUnderlyingMap Gmₛ Y.stack Y.action Z.stack Z.action w).left :=
    isClosedImmersion_equivariant_factor w g _ cw hgc
      (isClosedImmersion_coherentActionUnderlyingMap_comp b D.equivariantInclusion hbc D.inclusion.closed)
  have cellW : ((coherentActionUnderlyingMap Gmₛ Y.stack Y.action Z.stack Z.action w).left ≫
        Z.toStackOver.toBase : Y.toStackOver.X.toSchPseudofunctor ⟶
          (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor) ≅
      Y.toStackOver.toBase ≫ 𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor :=
    eqToIso (Over.w (coherentActionUnderlyingMap Gmₛ Y.stack Y.action Z.stack Z.action w)) ≪≫
      (Pseudofunctor.StrongTrans.rightUnitor Y.toStackOver.toBase).symm
  -- the two descents at the good pair
  let b' : EdidinGrahamStablePair (K := k) 1 jY Y.toStackOver.chowDimension :=
    ⟨a.codim, hcodim, a.pair, a.classifying, a.classifies⟩
  refine Exists.elim (exists_stage_base_cell w A.diagram B.diagram a hcodim) ?_
  intro hBase haux
  have hl := haux.1
  have hlQ := haux.2.1
  refine Nonempty.elim (haux.2.2) ?_
  intro e
  refine Exists.elim (hAf.exists_frame a) ?_
  intro 𝔣Z haux
  have hfZ := haux
  refine Exists.elim (hBf.exists_frame b') ?_
  intro 𝔣Y haux
  have hfY := haux
  -- the splitting on `Y`
  refine Exists.elim (exists_restrictedActionDescent w hactY hactZ dZ) ?_
  intro dW haux
  have hdW := haux
  have res := exists_component_splitting_along R C d hd b hbc g hgc w cw
    hactY CY cellY hactZ CZ cellZ dZ hdZ cellW dW hdW dY hdY
  refine Exists.elim res ?_
  intro dM haux
  refine Exists.elim (haux) ?_
  intro hdM haux
  refine Exists.elim (haux) ?_
  intro i₁ haux
  refine Exists.elim (haux) ?_
  intro i₂ haux
  have e₁ := haux.1
  have e₂ := haux.2.1
  have hi := haux.2.2.1
  have hi₁ := haux.2.2.2.1
  have hi₂ := haux.2.2.2.2
  -- Compare the restricted theory and the two summands using the same frame.
  let MY := (b'.mixed (qMap Y)).X
  let MZ := (a.mixed (qMap Z)).X
  let BY := (b'.mixed (bMap Y)).X
  let BZ := (a.mixed (bMap Z)).X
  let fY : StackInGroupoids.Hom MY BY := (B.diagram.stage b').left
  let fZ : StackInGroupoids.Hom MZ BZ := (A.diagram.stage a).left
  let hMY : IsDeligneMumford MY := ((Y.comparisons jY).mixedDM b').1
  let hMZ : IsDeligneMumford MZ := ((Z.comparisons jZ).mixedDM a).1
  let hBY : IsAlgebraicStack BY := (B.stageBase b').1
  let hBZ : IsAlgebraicStack BZ := (A.stageBase a).1
  let E : @RelativePerfectObstructionTheory MZ BZ fZ hMZ hBZ := A.stage a
  let E' : @RelativePerfectObstructionTheory MY BY fY hMY hBY := B.stage b'
  let m : StackOver.Hom (b'.mixed (qMap Y)) (a.mixed (qMap Z)) :=
    stackActionMixedQuotientMapAlong Gmₛ Y.stack Y.action a.classifying Z.stack Z.action w
  let l : StackInGroupoids.Hom BY BZ := (eqToHom (congrArg StackOver.toOver hBase)).left
  refine Exists.elim (GoodPairTorsorFrame.exists_descends_restriction w hw hactY hactZ a hcodim
    hMZ hMY (fZ := fZ) (fY := fY) hBZ hBY
    E.presentation E'.presentation l hl hlQ e
    (E.morphism ≫ (DerivedCategory.TStructure.t.truncGEπ (-1)).app _) CZ CY cellW _
    dZ dW hdW 𝔣Z hfZ) ?_
  intro 𝔣 h𝔣
  refine ⟨hBase, m,
    mixedQuotientMapComposition Y Z D.ambient w g (b ≫ D.equivariantInclusion) cw a.classifying, e, ?_⟩
  refine @isSplitObstructionRestriction_of_frames k _ D R N₀ N₁ hN₀ hN₁ Y b hbc
    actY hactY jY Y.toStackOver.chowDimension b' 𝔣 hMY fY hBY MZ BZ hMZ hBZ m.left fZ
    l e E E' CY _ _ _ _ dY dW dM ?_ 𝔣Y hfY h𝔣 i₁ i₂ hi e₁ e₂ ?_ ?_
  · dsimp +instances only [StackOver.toOver, EquivariantDMStack.toStackOver, Grp.X, Over.mk] at hdM ⊢
    with_reducible exact hdM
  · dsimp +instances only [StackOver.toOver, EquivariantDMStack.toStackOver,
      TorusObstructionFixedData.ambient, EquivariantDMStack.restrictGroup,
      TorusObstructionFixedData.fixed, trivialEquivariantDMStack,
      RelativeDmCotangentPresentation.cotangentObject] at hi₁ ⊢
    set_option backward.isDefEq.respectTransparency true in
      with_reducible exact hi₁
  · dsimp +instances only [StackOver.toOver, EquivariantDMStack.toStackOver,
      TorusObstructionFixedData.ambient, EquivariantDMStack.restrictGroup] at hi₂ ⊢
    set_option backward.isDefEq.respectTransparency true in
      with_reducible exact hi₂

end HodgeAtoms
