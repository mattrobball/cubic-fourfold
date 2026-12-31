module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_cut

import HodgeAtoms.Nodes.«def».qrr_flow.grr.match_cap
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_datum.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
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

/-- On a one-node cut the refined matching product of rational Chow classes intertwines the Chern characters of either factor with the corresponding pulled-back characters on the cut. -/
theorem qrrCutMatch {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)}
    {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂} {e : OneNodeMarks i₁ i₂ ≃ Fin k}
    (C : OneNodeCut Y β₁ β₂ β i₁ i₂ e) :
    ∃ K : CH[M(Y,n₁,β₁)] →ₗ[ℚ] CH[M(Y,n₂,β₂)] →ₗ[ℚ] CH[C.stack],
    (∀ (i j : ℤ) (a : rationalChowGroup M(Y,n₁,β₁).X i) (b : rationalChowGroup M(Y,n₂,β₂).X j),
      K (DirectSum.lof ℚ ℤ _ i a) (DirectSum.lof ℚ ℤ _ j b) =
        DirectSum.lof ℚ ℤ _ _ (refinedGysin C.matching_dm C.values_dm C.product_dm C.ι C.test
          (TopologicalSpace.dim Y.over.left) C.regular (i+j)
          ((bigJFixed_chow_product C.left_dm C.right_dm C.product_dm C.x C.y C.product i j).exists.choose a b))) ∧
    (∀ (E : StackFiniteLocallyFreeModule M(Y,n₁,β₁).X) (r : ℕ)
      (hr : ∀ z t, (E.pullback z).rank t = r) (l : ℕ),
      K.compr₂ (qrrFlowGRRCharacterTotal C.stack_dm
        (stackFiniteLocallyFree_pullback C.first.left E) r
        (stackFiniteLocallyFree_pullback_rank C.first.left E r hr) l) =
        K.comp (qrrFlowGRRCharacterTotal C.left_dm E r hr l)) ∧
    (∀ (E : StackFiniteLocallyFreeModule M(Y,n₂,β₂).X) (r : ℕ)
      (hr : ∀ z t, (E.pullback z).rank t = r) (l : ℕ),
      K.compr₂ (qrrFlowGRRCharacterTotal C.stack_dm
        (stackFiniteLocallyFree_pullback C.second.left E) r
        (stackFiniteLocallyFree_pullback_rank C.second.left E r hr) l) =
        (K.flip.comp (qrrFlowGRRCharacterTotal C.right_dm E r hr l)).flip) := by
  let D := TopologicalSpace.dim Y.over.left
  let B := fun i j : ℤ => ((bigJFixed_chow_product C.left_dm C.right_dm C.product_dm C.x C.y
    C.product i j).exists.choose).compr₂
      ((DirectSum.lof ℚ ℤ (fun m => rationalChowGroup C.stack.X m) (i+j-(D : ℤ))).comp
        (refinedGysin C.matching_dm C.values_dm C.product_dm C.ι C.test D C.regular (i+j)))
  let K : CH[M(Y,n₁,β₁)] →ₗ[ℚ] CH[M(Y,n₂,β₂)] →ₗ[ℚ] CH[C.stack] :=
    DirectSum.toModule ℚ ℤ _ fun i =>
      (DirectSum.toModule ℚ ℤ _ fun j => (B i j).flip).flip
  have hK (i j : ℤ) (a : rationalChowGroup M(Y,n₁,β₁).X i) (b : rationalChowGroup M(Y,n₂,β₂).X j) :
      K (DirectSum.lof ℚ ℤ _ i a) (DirectSum.lof ℚ ℤ _ j b) = B i j a b := by
    simp only [K, DirectSum.toModule_lof, LinearMap.flip_apply]
  refine ⟨K, hK, ?_, ?_⟩
  · intro E r hr l
    apply DirectSum.linearMap_ext
    intro i
    apply LinearMap.ext
    intro a
    apply DirectSum.linearMap_ext
    intro j
    apply LinearMap.ext
    intro b
    have eq := qrrMatchCapLeft C.left_dm C.right_dm C.product_dm C.x C.y C.product
      C.matching_dm C.values_dm C.ι C.test D C.regular C.stack_dm (𝟙 C.stack.toOver)
      (dmStackProperIdentity C.stack C.stack_dm) i j a b l E r hr
    dsimp only at eq
    rw [(chowProperPushforward_id ℂ _ C.stack_dm).2,
      (chowProperPushforward_id ℂ _ C.stack_dm).2] at eq
    simp only [LinearMap.comp_apply, LinearMap.compr₂_apply,
      hK, B, qrrFlowGRRCharacterTotal_lof]
    exact eq
  · intro E r hr l
    apply DirectSum.linearMap_ext
    intro i
    apply LinearMap.ext
    intro a
    apply DirectSum.linearMap_ext
    intro j
    apply LinearMap.ext
    intro b
    have eq := qrrMatchCapRight C.left_dm C.right_dm C.product_dm C.x C.y C.product
      C.matching_dm C.values_dm C.ι C.test D C.regular C.stack_dm (𝟙 C.stack.toOver)
      (dmStackProperIdentity C.stack C.stack_dm) i j a b l E r hr
    dsimp only at eq
    rw [(chowProperPushforward_id ℂ _ C.stack_dm).2,
      (chowProperPushforward_id ℂ _ C.stack_dm).2] at eq
    simp only [LinearMap.comp_apply, LinearMap.compr₂_apply, LinearMap.flip_apply,
      hK, B, qrrFlowGRRCharacterTotal_lof]
    exact eq

end HodgeAtoms
