module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.total_operators
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_resolution
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_datum.cotangent_rank.api
import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension.api
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.closed_immersion_twoFibreProductFst
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks.of_closed_immersion
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.isInvertible_rationalSectionPullbackTarget

public noncomputable section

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

/-- The first Chern class of a line bundle on all rational Chow groups of a stack. -/
def qrrFlowGRRLineTotal {X : StackOver B₀} (hX : IsSeparatedDMFiniteType X)
    (L : SheafOfModules.{1} (structureSheaf X.X.toSchPseudofunctor))
    (hL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor) L) :
    Module.End ℚ CH[X] :=
  DirectSum.toModule ℚ ℤ _ fun m => (DirectSum.lof ℚ ℤ _ (m - 1)).comp
    (@firstChernChowOperation ℂ _ X hX L hL m)

/-- The index of a bundle on the target, pulled back along a map `τ` to the stable maps: the
difference of the Chern characters of the two pulled back bundles of a resolution. -/
def qrrFlowGRRIndexAlong {F : SmoothProjectiveComplexVariety} {n : ℕ} {β : H₂(F)}
    {U : StableMapUniversalCurve F n β}
    {V : SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing (schemeStack F.scheme).toSchPseudofunctor))}
    (R : StableMapIndexResolution U (hM(F,n,β)).1 V)
    {T : StackOver B₀} (hT : IsSeparatedDMFiniteType T) (τ : StackOver.Hom T M(F,n,β)) (t : ℕ) :
    Module.End ℚ CH[T] :=
  qrrFlowGRRCharacterTotal hT (stackFiniteLocallyFree_pullback τ.left R.EA) R.rankA
      (stackFiniteLocallyFree_pullback_rank τ.left R.EA R.rankA R.rank_A) t -
    qrrFlowGRRCharacterTotal hT (stackFiniteLocallyFree_pullback τ.left R.EB) R.rankB
      (stackFiniteLocallyFree_pullback_rank τ.left R.EB R.rankB R.rank_B) t

section

variable {F : SmoothProjectiveComplexVariety} {n : ℕ} {β : H₂(F)} {C T : StackOver B₀}
  (hC : IsSeparatedDMFiniteType C) (hT : IsSeparatedDMFiniteType T)
  (φ : StackOver.Hom C M(F,n+1,β)) (q : StackOver.Hom C T)

/-- The Chern character in degree `l` of the bundle `E` at the extra marking, pulled back along
`φ`. -/
def qrrFlowGRRCharacterAlong (E : StackFiniteLocallyFreeModule (schemeStack F.scheme)) (r : ℕ)
    (hr : ∀ x t, (E.pullback x).rank t = r) (l : ℕ) : Module.End ℚ CH[C] :=
  let p := schemeStackMap (WidePullback.π (fun _ : Fin (n+1) => F.over.hom) 0)
  let ev := evaluationProductMorphism F (n+1) β
  qrrFlowGRRCharacterTotal hC (stackFiniteLocallyFree_pullback φ.left
      (stackFiniteLocallyFree_pullback ev.left (stackFiniteLocallyFree_pullback p E))) r
    (stackFiniteLocallyFree_pullback_rank φ.left _ r (stackFiniteLocallyFree_pullback_rank ev.left _
      r (stackFiniteLocallyFree_pullback_rank p E r hr))) l

/-- The term of the dualizing class for a family of curves `q : C ⟶ T` with a map `φ` to the stable
maps with an extra marking: pull back to `C`, apply the `k`-th power of the first Chern class of
the line `L` and the character of `E`, and push forward to `T`. -/
def qrrFlowGRRMainAlong (flat : IsFlatMorphismDMStacks q.left)
    (pure : IsPureRelativeDimensionDMStacks q.left 1) (hq : IsProperMorphismDMStacks hC hT q)
    (E : StackFiniteLocallyFreeModule (schemeStack F.scheme)) (r : ℕ)
    (hr : ∀ x t, (E.pullback x).rank t = r)
    (L : SheafOfModules.{1} (structureSheaf M(F,n+1,β).X.toSchPseudofunctor))
    (hL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf M(F,n+1,β).X.toSchPseudofunctor) L)
    (k l : ℕ) : Module.End ℚ CH[T] :=
  qrrFlowGRRPush hC hT q hq ∘ₗ (qrrFlowGRRCharacterAlong hC φ E r hr l *
    qrrFlowGRRLineTotal hC (rationalSectionPullbackTarget φ.left hC.1 (hM(F,n+1,β)).1 L)
      (isInvertible_rationalSectionPullbackTarget φ.left hC.1 (hM(F,n+1,β)).1 L hL) ^ k) ∘ₗ
    qrrFlowGRRPull hC hT q flat 1 pure

end

/-- The term of the nodes of one splitting type for a family of curves `q : C ⟶ T` with a map `φ` to
the stable maps with an extra marking: pull back to `C`, apply the Gysin map of the node, the powers
of the cotangent classes of the two branches and the character of `E`, and push forward to `T`. -/
def QrrFlowGRRNodeDatum.termAlong {F A : SmoothProjectiveComplexVariety} {j : F.over ⟶ A.over}
    {n : ℕ} {β : H₂(F)} {stable : β ≠ 0 ∨ 3 ≤ n + 1} {I : Finset (Fin n)} {d₁ d₂ : H₂(A)}
    (D : QrrFlowGRRNodeDatum F A j n β stable I d₁ d₂) {C T : StackOver B₀}
    (hC : IsSeparatedDMFiniteType C) (hT : IsSeparatedDMFiniteType T)
    (φ : StackOver.Hom C M(F,n+2,β)) (q : StackOver.Hom C T)
    (flat : IsFlatMorphismDMStacks q.left)
    (pure : IsPureRelativeDimensionDMStacks q.left 1) (hq : IsProperMorphismDMStacks hC hT q)
    (E : StackFiniteLocallyFreeModule (schemeStack F.scheme)) (r : ℕ)
    (hr : ∀ x t, (E.pullback x).rank t = r) (l a c : ℕ) : Module.End ℚ CH[T] :=
  let hA := hM(A,n+2,d₁+d₂)
  let g : StackOver.Hom C M(A,n+2,d₁+d₂) :=
    (show C.toOver ⟶ M(A,n+2,d₁+d₂).toOver from φ ≫ D.post)
  let hZ := twoFibreProduct_dmFiniteType D.hU hA hC D.node g
  let s := (StackOver.twoFibreProductSnd g D.node).left
  let P₁ := stackFiniteLocallyFree_pullback (s ≫ D.left.left) D.lineLeft
  let P₂ := stackFiniteLocallyFree_pullback (s ≫ D.right.left) D.lineRight
  let h₁ := stackFiniteLocallyFree_pullback_rank (s ≫ D.left.left) D.lineLeft 1 D.isLineLeft.rank_one
  let h₂ := stackFiniteLocallyFree_pullback_rank (s ≫ D.right.left) D.lineRight 1 D.isLineRight.rank_one
  let gysin : CH[C] →ₗ[ℚ] CH[StackOver.twoFibreProduct g D.node] :=
    DirectSum.toModule ℚ ℤ _ fun m => (DirectSum.lof ℚ ℤ _ _).comp
      (refinedGysin D.hU hA hC D.node g 2 D.regular m)
  let hf : IsProperMorphismDMStacks hZ hC (StackOver.twoFibreProductFst g D.node) :=
    isProperMorphismDMStacks_of_isClosedImmersion hZ hC _
      (isClosedImmersion_twoFibreProductFst D.node g
        ((isStackRegularClosedImmersionOfCodimension_iff _ _).1 D.regular).1)
  qrrFlowGRRPush hC hT q hq ∘ₗ qrrFlowGRRCharacterAlong hC φ E r hr l ∘ₗ
    qrrFlowGRRPush hZ hC (StackOver.twoFibreProductFst g D.node) hf ∘ₗ
    (qrrFlowGRRCharacterTotal hZ P₁ 1 h₁ 1 ^ a * qrrFlowGRRCharacterTotal hZ P₂ 1 h₂ 1 ^ c) ∘ₗ
    gysin ∘ₗ qrrFlowGRRPull hC hT q flat 1 pure

end HodgeAtoms
