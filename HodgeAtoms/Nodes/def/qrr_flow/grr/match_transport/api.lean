module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_cycle
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.marking_cycle
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.branch_sum
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.cut_product
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_weight
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.matched_flow
import all HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_cycle
import all HodgeAtoms.Nodes.«def».qrr_flow.grr.matched_flow
import all HodgeAtoms.Nodes.«def».qrr_flow.grr.node_weight
import HodgeAtoms.Nodes.«def».qrr_flow.three.model
public noncomputable section
open AlgebraicTopology

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

open Stack

set_option backward.isDefEq.respectTransparency false

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses)
open QRR
local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))


local notation "Tw" => qrrFlowTwistingOperationTotal
local notation "BC" => qrrFlowGRRBranchClass
local notation "NC" => qrrFlowGRRNodeCap
local notation "NP" => qrrFlowGRRNodePowers
local notation "NW" => qrrFlowGRRNodeWeight
local notation "EI" => qrrFlowGRREvalImage
local notation "Idx" => qrrFlowGRRWeightedIndex
local notation "SM" => stableMapDMRealization
local notation "Homog" F:arg n:arg β:arg k:arg =>
  DirectSum.summand ℚ (fun d => rationalChowGroup (StackOver.X (stableMapDMRealization F n β)) d) k

theorem qrrFlowGRRBoundaryCycle_eq (Y : SmoothProjectiveComplexVariety)
    (β δ δ₂ : H₂(Y)) {s : ℕ} (I : Finset (Fin s))
    (E : StackFiniteLocallyFreeModule (schemeStack Y.scheme)) (rE : ℕ)
    (hr : ∀ x t, (E.pullback x).rank t = rE) (l a₁ a₂ : ℕ)
    (z : CH[stableMapDMRealization Y (s+1) β]) :
    qrrFlowGRRBoundaryCycle Y β δ δ₂ I E rE hr l a₁ a₂ z ↔
  let π (n : ℕ) (r : Fin n) : schemePower Y.over n ⟶ Y.over :=
    Over.homMk (WidePullback.π (fun _ : Fin n => Y.over.hom) r)
      (WidePullback.π_arrow (fun _ : Fin n => Y.over.hom) r)
  let L := schemePower Y.over (I.card + 1)
  let R := schemePower Y.over (Iᶜ.card + 2)
  let a := π _ (Fin.last I.card)
  let b := π (Iᶜ.card + 2) 0
  let W := Over.mk (pullback.fst a.left b.left ≫ (a.left ≫ Y.over.hom))
  let wl : W ⟶ L := Over.homMk (pullback.fst a.left b.left)
    (by change _ ≫ L.hom = _ ≫ a.left ≫ _; rw [Over.w])
  let r : W ⟶ R := Over.homMk (pullback.snd a.left b.left)
    (by change _ ≫ R.hom = _ ≫ a.left ≫ _; rw [← Category.assoc, pullback.condition, Category.assoc, Over.w])
  let T := Over.mk (pullback.fst L.hom R.hom ≫ L.hom)
  let inc : W.left ⟶ T.left := pullback.lift wl.left r.left (by rw [Over.w, Over.w])
  let X := stableMapDMRealization Y (I.card + 1) δ
  let X' := stableMapDMRealization Y (Iᶜ.card + 2) δ₂
  let M := stableMapDMRealization Y (s + 1) β
  let N := TopologicalSpace.dim Y.over.left
  let i := descendantCycleDim Y (I.card + 1) (fun _ => 0) δ
  let j := descendantCycleDim Y (Iᶜ.card + 2) (fun _ => 0) δ₂
  let leftLabel : Fin I.card → Fin (s + 1) :=
    fun t => (I.orderEmbOfFin rfl t).castSucc
  let rightLabel : Fin (Iᶜ.card + 1) → Fin (s + 1) :=
    Fin.snoc (α := fun _ => Fin (s+1)) (fun t => (Iᶜ.orderEmbOfFin rfl t).castSucc) (Fin.last s)
  ∃ (hX : IsSeparatedDMFiniteType X) (hX' : IsSeparatedDMFiniteType X')
    (hM : IsSeparatedDMFiniteType M)
    (P : StackOver (Spec (.of ℂ))) (hP : IsSeparatedDMFiniteType P)
    (x : StackOver.Hom P X) (y : StackOver.Hom P X')
    (prod : IsTwoCartesian x.left y.left X.toBase X'.toBase)
    (hT : IsSeparatedDMFiniteType (schemeOverStack T))
    (hW : IsSeparatedDMFiniteType (schemeOverStack W))
    (test : StackOver.Hom P (schemeOverStack T))
    (ι : StackOver.Hom (schemeOverStack W) (schemeOverStack T))
    (reg : IsStackRegularClosedImmersionOfCodimension N ι.left),
    ι.left = schemeStackMap inc ∧ IsProperMorphismDMStacks hP hT test ∧
    Nonempty ((test.left ≫ schemeStackMap (pullback.fst L.hom R.hom) :
      P.X.toSchPseudofunctor ⟶ (schemeStack L.left).toSchPseudofunctor) ≅
        x.left ≫ (evaluationProductMorphism Y (I.card + 1) δ).left) ∧
    Nonempty ((test.left ≫ schemeStackMap (pullback.snd L.hom R.hom) :
      P.X.toSchPseudofunctor ⟶ (schemeStack R.left).toSchPseudofunctor) ≅
        y.left ≫ (evaluationProductMorphism Y (Iᶜ.card + 2) δ₂).left) ∧
    let Q := StackOver.twoFibreProduct test ι
    let hQ := twoFibreProduct_dmFiniteType hW hT hP ι test
    let u := StackOver.twoFibreProductFst test ι
    let v := StackOver.twoFibreProductSnd test ι
    let f : StackOver.Hom Q X := show Q.toOver ⟶ X.toOver from u ≫ x
    let g : StackOver.Hom Q X' := show Q.toOver ⟶ X'.toOver from u ≫ y
    let D := stackFiniteLocallyFree_pullback (schemeStackMap b.left) E
    let hD := stackFiniteLocallyFree_pullback_rank (schemeStackMap b.left) E rE hr
    let ev := (evaluationProductMorphism Y (Iᶜ.card + 2) δ₂).left
    let ch := (dmStackChernCharacter X' hX').1 (stackFiniteLocallyFree_pullback ev D)
      rE (stackFiniteLocallyFree_pullback_rank ev D rE hD) l (j - (a₂ : ℤ))
    let ext := (bigJFixed_chow_product hX hX' hP x y prod
      (i - (a₁ : ℤ)) (j - (a₂ : ℤ) - (l : ℤ))).exists.choose
    let matched := refinedGysin hW hT hP ι test N reg _
      (ext (stableMapPsiPower Y (I.card+1) δ (Fin.last _) a₁ i
        (virtualFundamentalClass Y (I.card + 1) δ i))
        (ch (stableMapPsiPower Y (Iᶜ.card+2) δ₂ 0 a₂ j
          (virtualFundamentalClass Y (Iᶜ.card + 2) δ₂ j))))
    ∃ (p : StackOver.Hom Q M) (hp : IsProperMorphismDMStacks hQ hM p)
      (e : OneNodeMarks (Fin.last I.card) (0 : Fin (Iᶜ.card+2)) ≃ Fin (s+1)),
      (∀ t : Fin I.card, e (.inl ⟨t.castSucc, (Fin.castSucc_lt_last t).ne⟩) = leftLabel t) ∧
      (∀ t : Fin (Iᶜ.card+1), e (.inr ⟨t.succ, Fin.succ_ne_zero t⟩) = rightLabel t) ∧
      Nonempty (OneNodeCutGluing Y (Fin.last I.card) 0 e f g p) ∧
      z = DirectSum.lof ℚ ℤ _ _ (chowProperPushforward ℂ _ hQ hM p hp matched) := by
  rw [qrrFlowGRRBoundaryCycle]

theorem qrrFlowGRRMatchIndex (F : SmoothProjectiveComplexVariety)
    {W : Finset ℤ} (V : W → FiniteLocallyFreeSheaf F.scheme)
    (n : ℕ) (S : Finset (Fin n)) (δ γ : H₂(F)) :
    let A := SM F (S.card+1) δ
    let B := SM F (Sᶜ.card+2) γ
    let M := SM F (n+1) (δ+γ)
    let N := NW F (Sᶜ.card+2) γ 0 V
    ∀ (K : CH[A] →ₗ[ℚ] CH[B] →ₗ[ℚ] CH[M]),
    (∀ (w : W) (E : StackFiniteLocallyFreeModule (schemeStack F.scheme)) (rE : ℕ)
        (hr : ∀ x t, (E.pullback x).rank t = rE),
      (∀ x, (V w).rank x = rE) →
      Nonempty ((SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
        (stackFiniteLocallyFree_toEtale E) ≅ (normalChartEtaleModule F.scheme).obj (V w).obj) →
      let J := fun (m : ℕ) (β : H₂(F)) (t : ℕ) =>
        stableMapIndexChernCharacterTotal m β ((normalChartEtaleModule F.scheme).obj (V w).obj)
          (SchemeEtaleZariski.zariskiEtaleModule_isFiniteLocallyFree F.scheme (V w)) t
      ∀ t : ℕ, 0 < t → ∀ (a : CH[A]) (b : CH[B]), J (n+1) (δ+γ) t (K a b) =
        K (J (S.card+1) δ t a) b + K a (J (Sᶜ.card+2) γ t b) -
          K a (NC F (Sᶜ.card+2) γ 0 E rE hr t b)) →
    ∀ t, 0 < t → ∀ x y, Idx (n+1) (δ+γ) V t (K x y) =
      K (Idx (S.card+1) δ V t x) y + K x (Idx (Sᶜ.card+2) γ V t y) - K x (N t y) := by
  intro A B M N K H
  · intro t ht a b'
    simp only [N, qrrFlowGRRWeightedIndex, qrrFlowGRRNodeWeight, LinearMap.sum_apply,
      LinearMap.smul_apply, map_sum, map_smul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← smul_add, ← smul_sub]
    let U := qrrFlowZero_model F (V w)
    exact congrArg (fun z : CH[M] => ((-1 : ℚ)^t * ((t-1).factorial : ℚ) * ((w : ℤ) : ℚ)⁻¹ ^ t) • z)
      (H w U.choose U.choose_spec.choose U.choose_spec.choose_spec.1
        U.choose_spec.choose_spec.2.1 U.choose_spec.choose_spec.2.2 t ht a b')

end HodgeAtoms
