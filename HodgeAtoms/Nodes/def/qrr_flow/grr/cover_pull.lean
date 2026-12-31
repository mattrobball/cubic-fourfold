module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.along_operators
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_chern_character_total
import HodgeAtoms.Nodes.«def».qrr_flow.grr.along_operators.lof.api
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_datum.api
import HodgeAtoms.Nodes.«def».qrr_flow.grr.total_operators.api
import HodgeAtoms.Nodes.«def».qrr_flow.grr.total_pull
import HodgeAtoms.Nodes.«def».qrr_flow.grr.character_pull
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_pull
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_value
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_datum.total.api
import HodgeAtoms.Nodes.«def».qrr_flow.grr.total_gysin
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_cut
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension.api
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.closed_immersion_twoFibreProductFst
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks.of_closed_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_chern_character_eq
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_chern_character_total.api
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_resolution_chern_character.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.isInvertible_rationalSectionPullbackTarget

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

open Stack QRR

set_option backward.isDefEq.respectTransparency false

local notation "B₀" => Spec (CommRingCat.of ℂ)
local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "hM(" Y "," n "," β ")" => stableMapDMRealization_dm Y n β
set_option quotPrecheck false in
local notation "pf(" j "," β ")" =>
  IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β
set_option quotPrecheck false in
local notation "fg(" F "," n "," β "," s ")" =>
  (actualStabilizationStableRange F n β s).2.val.2.1

/-- Flat pullback takes the index of a bundle to the pulled back index. -/
theorem qrrFlowGRRPull_index {F : SmoothProjectiveComplexVariety} {n : ℕ} {β : H₂(F)}
    {T : StackOver B₀} (hT : IsSeparatedDMFiniteType T) (τ : StackOver.Hom T M(F,n,β)) (e : ℕ)
    (flatτ : IsFlatMorphismDMStacks τ.left) (pureτ : IsPureRelativeDimensionDMStacks τ.left e)
    {U : StableMapUniversalCurve F n β}
    {V : SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing (schemeStack F.scheme).toSchPseudofunctor))}
    (hV : SheafOfModules.isFiniteLocallyFree (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing (schemeStack F.scheme).toSchPseudofunctor)) V)
    (R : StableMapIndexResolution U (hM(F,n,β)).1 V) (t : ℕ) (y : CH[M(F,n,β)]) :
    qrrFlowGRRPull hT hM(F,n,β) τ flatτ e pureτ (stableMapIndexChernCharacterTotal n β V hV t y) =
      qrrFlowGRRIndexAlong R hT τ t (qrrFlowGRRPull hT hM(F,n,β) τ flatτ e pureτ y) := by
  have h : stableMapIndexChernCharacterTotal n β V hV t =
      qrrFlowGRRCharacterTotal hM(F,n,β) R.EA R.rankA R.rank_A t -
        qrrFlowGRRCharacterTotal hM(F,n,β) R.EB R.rankB R.rank_B t := by
    refine DirectSum.linearMap_ext ℚ fun m => LinearMap.ext fun γ => ?_
    simp only [LinearMap.comp_apply, LinearMap.sub_apply]
    rw [stableMapIndexChernCharacterTotal_lof, stableMapIndexChernCharacter_eq U V hV R t m,
      StableMapIndexResolution.chernCharacter_def, qrrFlowGRRCharacterTotal_lof,
      qrrFlowGRRCharacterTotal_lof, ← map_sub]
    rfl
  rw [h, qrrFlowGRRIndexAlong_eq, LinearMap.sub_apply, LinearMap.sub_apply, map_sub,
    qrrFlowGRRCharacterTotal_pull, qrrFlowGRRCharacterTotal_pull]

section

variable {F : SmoothProjectiveComplexVariety} {n : ℕ} {β : H₂(F)} (stable : β ≠ 0 ∨ 3 ≤ n)
  {C T : StackOver B₀} (hC : IsSeparatedDMFiniteType C) (hT : IsSeparatedDMFiniteType T)
  (φ : StackOver.Hom C M(F,n+1,β)) (q : StackOver.Hom C T) (τ : StackOver.Hom T M(F,n,β))
  (sq : IsTwoCartesian φ.left q.left fg(F,n,β,stable).left τ.left)
  (flatq : IsFlatMorphismDMStacks q.left) (pureq : IsPureRelativeDimensionDMStacks q.left 1)
  (hq : IsProperMorphismDMStacks hC hT q)
  (flat : IsFlatMorphismDMStacks fg(F,n,β,stable).left)
  (pure : IsPureRelativeDimensionDMStacks fg(F,n,β,stable).left 1)
  (hp : IsProperMorphismDMStacks hM(F,n+1,β) hM(F,n,β) fg(F,n,β,stable))
  (e : ℕ) (flatτ : IsFlatMorphismDMStacks τ.left) (pureτ : IsPureRelativeDimensionDMStacks τ.left e)
  (E : StackFiniteLocallyFreeModule (schemeStack F.scheme)) (r : ℕ)
  (hr : ∀ x t, (E.pullback x).rank t = r)

include sq in
/-- Flat pullback takes the term of the dualizing class to that of the pulled back curve. -/
theorem qrrFlowGRRPull_main
    (L : SheafOfModules.{1} (structureSheaf M(F,n+1,β).X.toSchPseudofunctor))
    (hL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf M(F,n+1,β).X.toSchPseudofunctor) L)
    (k l : ℕ) (y : CH[M(F,n,β)]) :
    qrrFlowGRRPull hT hM(F,n,β) τ flatτ e pureτ
        (qrrFlowGRRPush hM(F,n+1,β) hM(F,n,β) fg(F,n,β,stable) hp
          (qrrFlowGRRExtraCharacter F n β E r hr l
            ((qrrFlowGRRLineTotal hM(F,n+1,β) L hL ^ k)
              (qrrFlowGRRPull hM(F,n+1,β) hM(F,n,β) fg(F,n,β,stable) flat 1 pure y)))) =
      qrrFlowGRRMainAlong hC hT φ q flatq pureq hq E r hr L hL k l
        (qrrFlowGRRPull hT hM(F,n,β) τ flatτ e pureτ y) := by
  obtain ⟨flatφ, pureφ⟩ := qrrFlowGRRSquare_flat sq flatτ pureτ
  have hL' := isInvertible_rationalSectionPullbackTarget φ.left hC.1 (hM(F,n+1,β)).1 L hL
  rw [qrrFlowGRRMainAlong_apply (hL' := hL'), qrrFlowGRRExtraCharacter_eq,
    qrrFlowGRRCharacterAlong_eq,
    qrrFlowGRRPull_push hM(F,n+1,β) hM(F,n,β) hT hC sq flatτ pureτ flatφ pureφ hp hq,
    qrrFlowGRRCharacterTotal_pull, qrrFlowGRRPull_line hC hM(F,n+1,β) φ flatφ e pureφ L hL hL',
    qrrFlowGRRPull_pull hM(F,n+1,β) hM(F,n,β) hT hC sq flatτ pureτ flatφ pureφ flat pure flatq pureq]

end

/-- Flat pullback takes the term of the nodes to that of the pulled back curve. -/
theorem qrrFlowGRRPull_node {F A : SmoothProjectiveComplexVariety} {j : F.over ⟶ A.over}
    [AlgebraicGeometry.IsClosedImmersion j.left]
    {n : ℕ} {β : H₂(F)} {stable : β ≠ 0 ∨ 3 ≤ n + 1} {I : Finset (Fin n)} {d₁ d₂ : H₂(A)}
    (D : QrrFlowGRRNodeDatum F A j n β stable I d₁ d₂)
    {C T : StackOver B₀} (hC : IsSeparatedDMFiniteType C) (hT : IsSeparatedDMFiniteType T)
    (φ : StackOver.Hom C M(F,n+2,β)) (q : StackOver.Hom C T) (τ : StackOver.Hom T M(F,n+1,β))
    (sq : IsTwoCartesian φ.left q.left fg(F,n+1,β,stable).left τ.left)
    (flatq : IsFlatMorphismDMStacks q.left) (pureq : IsPureRelativeDimensionDMStacks q.left 1)
    (hq : IsProperMorphismDMStacks hC hT q)
    (flat : IsFlatMorphismDMStacks fg(F,n+1,β,stable).left)
    (pure : IsPureRelativeDimensionDMStacks fg(F,n+1,β,stable).left 1)
    (e : ℕ) (flatτ : IsFlatMorphismDMStacks τ.left)
    (pureτ : IsPureRelativeDimensionDMStacks τ.left e)
    (E : StackFiniteLocallyFreeModule (schemeStack F.scheme)) (r : ℕ)
    (hr : ∀ x t, (E.pullback x).rank t = r) (l a c : ℕ) (y : CH[M(F,n+1,β)]) :
    qrrFlowGRRPull hT hM(F,n+1,β) τ flatτ e pureτ (D.term E r hr flat pure l a c y) =
      D.termAlong hC hT φ q flatq pureq hq E r hr l a c
        (qrrFlowGRRPull hT hM(F,n+1,β) τ flatτ e pureτ y) := by
  classical
  obtain ⟨flatφ, pureφ⟩ := qrrFlowGRRSquare_flat sq flatτ pureτ
  let g : StackOver.Hom C M(A,n+2,d₁+d₂) := (show C.toOver ⟶ M(A,n+2,d₁+d₂).toOver from φ ≫ D.post)
  have hZ := twoFibreProduct_dmFiniteType D.hU hM(A,n+2,d₁+d₂) hM(F,n+2,β) D.node D.post
  have hZ₁ := twoFibreProduct_dmFiniteType D.hU hM(A,n+2,d₁+d₂) hC D.node g
  have hf : IsProperMorphismDMStacks hZ₁ hC (StackOver.twoFibreProductFst g D.node) :=
    isProperMorphismDMStacks_of_isClosedImmersion hZ₁ hC _ (isClosedImmersion_twoFibreProductFst D.node g
      ((isStackRegularClosedImmersionOfCodimension_iff _ _).1 D.regular).1)
  obtain ⟨ψ, flatψ, pureψ, sqψ, cell, hgy⟩ := qrrFlowGRRGysin_pull D.hU hM(A,n+2,d₁+d₂) hM(F,n+2,β) hC
    D.node D.post 2 D.regular φ flatφ e pureφ g rfl hZ hZ₁
  let left' : StackOver.Hom (StackOver.twoFibreProduct g D.node) T :=
    show (StackOver.twoFibreProduct g D.node).toOver ⟶ T.toOver from
      StackOver.twoFibreProductFst g D.node ≫ q
  have hl : IsProperMorphismDMStacks hZ₁ hT left' := dmStackProperComposition hZ₁ hC hT _ q hf hq
  have big : IsTwoCartesian ψ.left left'.left D.toMaps.left τ.left :=
    isTwoCartesian_swap (isTwoCartesian_paste_left (isTwoCartesian_swap sq) (isTwoCartesian_swap sqψ)
      rfl rfl)
  have eE := qrrFlowGRRNode_bundle D hC φ hZ₁ ψ sqψ E
  have eL := qrrFlowGRRBundle_comp hZ₁.1 hZ.1 hM(A,I.card+1,d₁).1 ψ.left
    ((StackOver.twoFibreProductSnd D.post D.node).left ≫ D.left.left)
    ((StackOver.twoFibreProductSnd g D.node).left ≫ D.left.left) (qrrFlowGRRCell_right cell D.left.left)
    D.lineLeft
  have eR := qrrFlowGRRBundle_comp hZ₁.1 hZ.1 hM(A,Iᶜ.card+2,d₂).1 ψ.left
    ((StackOver.twoFibreProductSnd D.post D.node).left ≫ D.right.left)
    ((StackOver.twoFibreProductSnd g D.node).left ≫ D.right.left) (qrrFlowGRRCell_right cell D.right.left)
    D.lineRight
  rw [D.term_apply E r hr flat pure l a c hZ,
    D.termAlong_apply E r hr hC hT φ q flatq pureq hq l a c g rfl hZ₁ hf,
    qrrFlowGRRPull_push hZ hM(F,n+1,β) hT hZ₁ big flatτ pureτ flatψ pureψ D.proper hl,
    qrrFlowGRRPush_comp hZ₁ hC hT (StackOver.twoFibreProductFst g D.node) q left' rfl hf hq hl]
  refine congrArg (qrrFlowGRRPush hC hT q hq) ?_
  rw [qrrFlowGRRCharacterAlong_eq, ← qrrFlowGRRPush_character hZ₁ hC _ hf]
  refine congrArg (qrrFlowGRRPush hZ₁ hC (StackOver.twoFibreProductFst g D.node) hf) ?_
  rw [qrrFlowGRRCharacterTotal_pull, qrrFlowGRRCharacterTotal_congr hZ₁ _ _ r _
      (stackFiniteLocallyFree_pullback_rank _ _ r (stackFiniteLocallyFree_pullback_rank φ.left _ r
        (stackFiniteLocallyFree_pullback_rank _ _ r (stackFiniteLocallyFree_pullback_rank _ E r hr)))) eE l,
    qrrFlowGRRCharacterPow_pull hZ₁ hZ ψ flatψ e pureψ _ _ 1 _ _ eL,
    qrrFlowGRRCharacterPow_pull hZ₁ hZ ψ flatψ e pureψ _ _ 1 _ _ eR, ← hgy,
    qrrFlowGRRPull_pull hM(F,n+2,β) hM(F,n+1,β) hT hC sq flatτ pureτ flatφ pureφ flat pure flatq pureq]

end HodgeAtoms
