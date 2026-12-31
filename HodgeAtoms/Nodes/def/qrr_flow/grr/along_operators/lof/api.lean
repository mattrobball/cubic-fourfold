module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.along_operators
import all HodgeAtoms.Nodes.«def».qrr_flow.grr.total_operators
import all HodgeAtoms.Nodes.«def».qrr_flow.grr.along_operators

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

variable {X Y : StackOver B₀} (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
  (f : StackOver.Hom X Y)

/-- Proper pushforward of a class of one degree. -/
theorem qrrFlowGRRPush_lof (hf : IsProperMorphismDMStacks hX hY f) (m : ℤ)
    (x : rationalChowGroup X.X m) :
    qrrFlowGRRPush hX hY f hf (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup X.X d) m x) =
      DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m
        (chowProperPushforward ℂ m hX hY f hf x) :=
  DirectSum.toModule_lof ℚ m x

/-- Flat pullback of a class of one degree. -/
theorem qrrFlowGRRPull_lof (hf : IsFlatMorphismDMStacks f.left) (d : ℕ)
    (hd : IsPureRelativeDimensionDMStacks f.left d) (m : ℤ) (x : rationalChowGroup Y.X m) :
    qrrFlowGRRPull hX hY f hf d hd (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m x) =
      DirectSum.lof ℚ ℤ (fun d => rationalChowGroup X.X d) (m + (d : ℤ))
        (rationalChowFlatPullback hX hY f hf d hd m x) :=
  DirectSum.toModule_lof ℚ m x

/-- The first Chern class of a line bundle on a class of one degree. -/
theorem qrrFlowGRRLineTotal_lof (L : SheafOfModules.{1} (structureSheaf X.X.toSchPseudofunctor))
    (hL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor) L)
    (m : ℤ) (x : rationalChowGroup X.X m) :
    qrrFlowGRRLineTotal hX L hL (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup X.X d) m x) =
      DirectSum.lof ℚ ℤ (fun d => rationalChowGroup X.X d) (m - 1)
        (@firstChernChowOperation ℂ _ X hX L hL m x) :=
  DirectSum.toModule_lof ℚ m x

/-- The pulled back index is the difference of the characters of the pulled back bundles of the
resolution. -/
theorem qrrFlowGRRIndexAlong_eq {F : SmoothProjectiveComplexVariety} {n : ℕ} {β : H₂(F)}
    {U : StableMapUniversalCurve F n β}
    {V : SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing (schemeStack F.scheme).toSchPseudofunctor))}
    (R : StableMapIndexResolution U (hM(F,n,β)).1 V)
    {T : StackOver B₀} (hT : IsSeparatedDMFiniteType T) (τ : StackOver.Hom T M(F,n,β)) (t : ℕ) :
    qrrFlowGRRIndexAlong R hT τ t =
      qrrFlowGRRCharacterTotal hT (stackFiniteLocallyFree_pullback τ.left R.EA) R.rankA
          (stackFiniteLocallyFree_pullback_rank τ.left R.EA R.rankA R.rank_A) t -
        qrrFlowGRRCharacterTotal hT (stackFiniteLocallyFree_pullback τ.left R.EB) R.rankB
          (stackFiniteLocallyFree_pullback_rank τ.left R.EB R.rankB R.rank_B) t := by
  rfl

/-- The character of a bundle at the extra marking is pulled back from the stable maps. -/
theorem qrrFlowGRRCharacterAlong_eq {F : SmoothProjectiveComplexVariety} {n : ℕ} {β : H₂(F)}
    {C : StackOver B₀} (hC : IsSeparatedDMFiniteType C) (φ : StackOver.Hom C M(F,n+1,β))
    (E : StackFiniteLocallyFreeModule (schemeStack F.scheme)) (r : ℕ)
    (hr : ∀ x t, (E.pullback x).rank t = r) (l : ℕ) :
    let p := schemeStackMap (WidePullback.π (fun _ : Fin (n+1) => F.over.hom) 0)
    let ev := evaluationProductMorphism F (n+1) β
    qrrFlowGRRCharacterAlong hC φ E r hr l =
      qrrFlowGRRCharacterTotal hC (stackFiniteLocallyFree_pullback φ.left
        (stackFiniteLocallyFree_pullback ev.left (stackFiniteLocallyFree_pullback p E))) r
      (stackFiniteLocallyFree_pullback_rank φ.left _ r (stackFiniteLocallyFree_pullback_rank ev.left _
        r (stackFiniteLocallyFree_pullback_rank p E r hr))) l := by
  intro p ev
  rfl

/-- The value of the term of the dualizing class. -/
theorem qrrFlowGRRMainAlong_apply {F : SmoothProjectiveComplexVariety} {n : ℕ} {β : H₂(F)}
    {C T : StackOver B₀} (hC : IsSeparatedDMFiniteType C) (hT : IsSeparatedDMFiniteType T)
    (φ : StackOver.Hom C M(F,n+1,β)) (q : StackOver.Hom C T)
    (flat : IsFlatMorphismDMStacks q.left)
    (pure : IsPureRelativeDimensionDMStacks q.left 1) (hq : IsProperMorphismDMStacks hC hT q)
    (E : StackFiniteLocallyFreeModule (schemeStack F.scheme)) (r : ℕ)
    (hr : ∀ x t, (E.pullback x).rank t = r)
    (L : SheafOfModules.{1} (structureSheaf M(F,n+1,β).X.toSchPseudofunctor))
    (hL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf M(F,n+1,β).X.toSchPseudofunctor) L)
    (hL' : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf C.X.toSchPseudofunctor)
      (rationalSectionPullbackTarget φ.left hC.1 (hM(F,n+1,β)).1 L))
    (k l : ℕ) (y : CH[T]) :
    qrrFlowGRRMainAlong hC hT φ q flat pure hq E r hr L hL k l y =
      qrrFlowGRRPush hC hT q hq (qrrFlowGRRCharacterAlong hC φ E r hr l
        ((qrrFlowGRRLineTotal hC (rationalSectionPullbackTarget φ.left hC.1 (hM(F,n+1,β)).1 L) hL' ^ k)
          (qrrFlowGRRPull hC hT q flat 1 pure y))) := by
  rfl

end HodgeAtoms
