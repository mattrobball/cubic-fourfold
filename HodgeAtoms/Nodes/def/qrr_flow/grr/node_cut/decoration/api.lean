module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_cut

import all HodgeAtoms.Nodes.«def».qrr_flow.grr.node_cut
import HodgeAtoms.Nodes.«def».qrr_flow.grr.cut_psi
import HodgeAtoms.Nodes.«def».qrr_flow.grr.cut_match
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_pull
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_line
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_cut.comparison.api
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_datum.cotangent_rank.api
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_datum.api
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_psi_power_total.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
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

/-- For a bilinear pairing intertwining the actions of two branch endomorphisms and a further endomorphism on the right, the corresponding powers can be applied before pairing. -/
theorem qrrCutDecoration {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module ℚ X] [Module ℚ Y] [Module ℚ Z] (K : X →ₗ[ℚ] Y →ₗ[ℚ] Z)
    {P : Module.End ℚ X} {R E : Module.End ℚ Y} {p r e : Module.End ℚ Z}
    (hp : K.compr₂ p = K.comp P) (hr : K.compr₂ r = (K.flip.comp R).flip)
    (he : K.compr₂ e = (K.flip.comp E).flip) (a c : ℕ) (x : X) (y : Y) :
    (e * (p ^ a * r ^ c)) (K x y) = K ((P ^ a) x) (E ((R ^ c) y)) := by
  have h₁ (i : ℕ) (w : Y) : (p ^ i) (K x w) = K ((P ^ i) x) w := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]
      exact LinearMap.congr_fun (LinearMap.congr_fun hp _) _
  have h₂ (i : ℕ) : (r ^ i) (K x y) = K x ((R ^ i) y) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]
      exact LinearMap.congr_fun (LinearMap.congr_fun hr _) _
  rw [mul_apply_eq_comp, mul_apply_eq_comp, h₂, h₁]
  exact LinearMap.congr_fun (LinearMap.congr_fun he _) _

/-- Applying the branch characters to the split virtual class is matching the psi-decorated virtual classes after applying the evaluation character on the right. -/
theorem qrrCutApply {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)}
    {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂} {e : OneNodeMarks i₁ i₂ ≃ Fin k}
    (C : OneNodeCut Y β₁ β₂ β i₁ i₂ e)
    (P : StackFiniteLocallyFreeModule M(Y,n₁,β₁).X) (hP : QrrFlowGRRCotangentBundle Y n₁ β₁ i₁ P)
    (R : StackFiniteLocallyFreeModule M(Y,n₂,β₂).X) (hR : QrrFlowGRRCotangentBundle Y n₂ β₂ i₂ R)
    (E : StackFiniteLocallyFreeModule M(Y,n₂,β₂).X) (r : ℕ) (hr : ∀ z t, (E.pullback z).rank t = r)
    (l a c : ℕ) :
    let i := descendantCycleDim Y n₁ (fun _ => 0) β₁
    let j := descendantCycleDim Y n₂ (fun _ => 0) β₂
    let ch := (dmStackChernCharacter M(Y,n₂,β₂) C.right_dm).1 E r hr l (j - (c : ℤ))
    let ext := (bigJFixed_chow_product C.left_dm C.right_dm C.product_dm C.x C.y C.product
      (i - (a : ℤ)) (j - (c : ℤ) - (l : ℤ))).exists.choose
    qrrFlowGRRNodeCharacter C.stack_dm
      (stackFiniteLocallyFree_pullback C.second.left E)
      (stackFiniteLocallyFree_pullback C.first.left P)
      (stackFiniteLocallyFree_pullback C.second.left R) r
      (stackFiniteLocallyFree_pullback_rank _ E r hr)
      (stackFiniteLocallyFree_pullback_rank _ P 1 hP.rank_one)
      (stackFiniteLocallyFree_pullback_rank _ R 1 hR.rank_one) l a c
      (DirectSum.lof ℚ ℤ _ _ C.splitClass) =
    DirectSum.lof ℚ ℤ _ _ (refinedGysin C.matching_dm C.values_dm C.product_dm C.ι C.test
      (TopologicalSpace.dim Y.over.left) C.regular _
      (ext (stableMapPsiPower Y n₁ β₁ i₁ a i (virtualFundamentalClass Y n₁ β₁ i))
        (ch (stableMapPsiPower Y n₂ β₂ i₂ c j (virtualFundamentalClass Y n₂ β₂ j))))) := by
  intro i j ch ext
  obtain ⟨K,hK,hL,hB⟩ := qrrCutMatch C
  have eq := qrrCutDecoration K (hL P 1 hP.rank_one 1)
    (hB R 1 hR.rank_one 1) (hB E r hr l) a c
    (DirectSum.lof ℚ ℤ _ i (virtualFundamentalClass Y n₁ β₁ i))
    (DirectSum.lof ℚ ℤ _ j (virtualFundamentalClass Y n₂ β₂ j))
  have e₁ : stableMapPsiPowerTotal Y n₁ β₁ i₁ a =
      qrrFlowGRRCharacterTotal C.left_dm P 1 hP.rank_one 1 ^ a := qrrCutPsi Y n₁ β₁ i₁ P hP _ a
  have e₂ : stableMapPsiPowerTotal Y n₂ β₂ i₂ c =
      qrrFlowGRRCharacterTotal C.right_dm R 1 hR.rank_one 1 ^ c := qrrCutPsi Y n₂ β₂ i₂ R hR _ c
  rw [hK, ← e₁, ← e₂, stableMapPsiPowerTotal_lof, stableMapPsiPowerTotal_lof,
    qrrFlowGRRCharacterTotal_lof, hK] at eq
  exact eq

/-- On the cut the node character is computed with the two marked cotangent bundles of the branches and evaluation at the first mark on the right. -/
theorem qrrCutNodeCharacter {F A : SmoothProjectiveComplexVariety}
    {j : F.over ⟶ A.over} {n : ℕ} {β : H₂(F)}
    {stable : β ≠ 0 ∨ 3 ≤ n + 1} {I : Finset (Fin n)} {d₁ d₂ : H₂(A)}
    {D : QrrFlowGRRNodeDatum F A j n β stable I d₁ d₂}
    (E : StackFiniteLocallyFreeModule (schemeStack F.scheme)) (r : ℕ)
    (hr : ∀ x t, (E.pullback x).rank t = r)
    {x₁ x₂ : H₂(F)} (K : QrrFlowGRRNodeCut D x₁ x₂) (l a c : ℕ)
    (hE : ∀ x t, ((stackFiniteLocallyFree_pullback K.toNodes.left
      (stackFiniteLocallyFree_pullback D.nodeValue E)).pullback x).rank t = r)
    (h₁ : ∀ x t, ((stackFiniteLocallyFree_pullback K.toNodes.left D.lineAtLeft).pullback x).rank t = 1)
    (h₂ : ∀ x t, ((stackFiniteLocallyFree_pullback K.toNodes.left D.lineAtRight).pullback x).rank t = 1) 
    (P : StackFiniteLocallyFreeModule M(F,I.card+1,x₁).X)
    (hP : QrrFlowGRRCotangentBundle F (I.card+1) x₁ (Fin.last I.card) P)
    (R : StackFiniteLocallyFreeModule M(F,Iᶜ.card+2,x₂).X)
    (hR : QrrFlowGRRCotangentBundle F (Iᶜ.card+2) x₂ 0 R) :
    let v := schemeStackMap (WidePullback.π (fun _ : Fin (Iᶜ.card+2) => F.over.hom) 0)
    let y := (evaluationProductMorphism F (Iᶜ.card+2) x₂).left
    let B := stackFiniteLocallyFree_pullback y (stackFiniteLocallyFree_pullback v E)
    let hB := stackFiniteLocallyFree_pullback_rank y _ r
      (stackFiniteLocallyFree_pullback_rank v E r hr)
    qrrFlowGRRNodeCharacter K.cut.stack_dm
      (stackFiniteLocallyFree_pullback K.toNodes.left (stackFiniteLocallyFree_pullback D.nodeValue E))
      (stackFiniteLocallyFree_pullback K.toNodes.left D.lineAtLeft)
      (stackFiniteLocallyFree_pullback K.toNodes.left D.lineAtRight) r hE h₁ h₂ l a c =
    qrrFlowGRRNodeCharacter K.cut.stack_dm
      (stackFiniteLocallyFree_pullback K.cut.second.left B)
      (stackFiniteLocallyFree_pullback K.cut.first.left P)
      (stackFiniteLocallyFree_pullback K.cut.second.left R) r
      (stackFiniteLocallyFree_pullback_rank _ B r hB)
      (stackFiniteLocallyFree_pullback_rank _ P 1 hP.rank_one)
      (stackFiniteLocallyFree_pullback_rank _ R 1 hR.rank_one) l a c := by
  intro v y B hB
  have e₁ := qrrCutComparison K.isPostLeft hP D.isLineLeft K.cut.stack_dm.1 D.nodes_dm.1
    K.cut.first.left K.toNodes.left ((StackOver.twoFibreProductSnd D.post D.node).left ≫ D.left.left)
    K.left_eq
  have e₂ := qrrCutComparison K.isPostRight hR D.isLineRight K.cut.stack_dm.1 D.nodes_dm.1
    K.cut.second.left K.toNodes.left ((StackOver.twoFibreProductSnd D.post D.node).left ≫ D.right.left)
    K.right_eq
  have e₃ := qrrCutBundle K.cut.stack_dm.1 D.nodes_dm.1 K.cut.right_dm.1
    (schemeStack_isDeligneMumford (schemePower F.over (Iᶜ.card+2)).left)
    (schemeStack_isDeligneMumford F.scheme) K.toNodes.left D.nodeValue K.cut.second.left y v K.value_eq E
  exact congrArg₂ (· * ·)
    (qrrFlowGRRCharacterTotal_congr K.cut.stack_dm _ _ r hE
      (stackFiniteLocallyFree_pullback_rank _ B r hB) e₃ l)
    (congrArg₂ (· * ·)
      (congrArg (· ^ a) (qrrFlowGRRCharacterTotal_congr K.cut.stack_dm _ _ 1 h₁
        (stackFiniteLocallyFree_pullback_rank _ P 1 hP.rank_one) e₁ 1))
      (congrArg (· ^ c) (qrrFlowGRRCharacterTotal_congr K.cut.stack_dm _ _ 1 h₂
        (stackFiniteLocallyFree_pullback_rank _ R 1 hR.rank_one) e₂ 1)))

end HodgeAtoms
