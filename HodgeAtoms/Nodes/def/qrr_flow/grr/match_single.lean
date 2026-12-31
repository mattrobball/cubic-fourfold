module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_cycle
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.marking_cycle
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.branch_sum
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.cut_product
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_weight
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.matched_flow
import HodgeAtoms.Nodes.«def».qrr_flow.grr.cut_normalization
import HodgeAtoms.Nodes.«def».qrr_flow.grr.index_projection
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_resolution_chern_character.api
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_chern_character_total.api
import HodgeAtoms.Nodes.«def».qrr_flow.grr.match_cap
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_weight.api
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

theorem qrrFlowGRRMatchSingle (Y : SmoothProjectiveComplexVariety)
    (s : ℕ) (I : Finset (Fin s)) (δ δ₂ : H₂(Y))
    (hδ : δ ≠ 0 ∨ 3 ≤ I.card+1) (hγ : δ₂ ≠ 0 ∨ 3 ≤ Iᶜ.card+2)
    (V : FiniteLocallyFreeSheaf Y.scheme) :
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
  let M := stableMapDMRealization Y (s + 1) (δ+δ₂)
  let N := TopologicalSpace.dim Y.over.left
  let i := descendantCycleDim Y (I.card + 1) (fun _ => 0) δ
  let j := descendantCycleDim Y (Iᶜ.card + 2) (fun _ => 0) δ₂
  let leftLabel : Fin I.card → Fin (s + 1) :=
    fun t => (I.orderEmbOfFin rfl t).castSucc
  let rightLabel : Fin (Iᶜ.card + 1) → Fin (s + 1) :=
    Fin.snoc (α := fun _ => Fin (s+1)) (fun t => (Iᶜ.orderEmbOfFin rfl t).castSucc) (Fin.last s)
  ∀ (hX : IsSeparatedDMFiniteType X) (hX' : IsSeparatedDMFiniteType X')
    (hM : IsSeparatedDMFiniteType M)
    (P : StackOver (Spec (.of ℂ))) (hP : IsSeparatedDMFiniteType P)
    (x : StackOver.Hom P X) (y : StackOver.Hom P X')
    (prod : IsTwoCartesian x.left y.left X.toBase X'.toBase)
    (hT : IsSeparatedDMFiniteType (schemeOverStack T))
    (hW : IsSeparatedDMFiniteType (schemeOverStack W))
    (test : StackOver.Hom P (schemeOverStack T))
    (ι : StackOver.Hom (schemeOverStack W) (schemeOverStack T))
    (reg : IsStackRegularClosedImmersionOfCodimension N ι.left),
    let Q := StackOver.twoFibreProduct test ι
    let hQ := twoFibreProduct_dmFiniteType hW hT hP ι test
    let u := StackOver.twoFibreProductFst test ι
    let v := StackOver.twoFibreProductSnd test ι
    let f : StackOver.Hom Q X := show Q.toOver ⟶ X.toOver from u ≫ x
    let g : StackOver.Hom Q X' := show Q.toOver ⟶ X'.toOver from u ≫ y
    ∀ (p : StackOver.Hom Q M) (hp : IsProperMorphismDMStacks hQ hM p)
      (e : OneNodeMarks (Fin.last I.card) (0 : Fin (Iᶜ.card+2)) ≃ Fin (s+1)),
      (∀ t : Fin I.card, e (.inl ⟨t.castSucc, (Fin.castSucc_lt_last t).ne⟩) = leftLabel t) →
      (∀ t : Fin (Iᶜ.card+1), e (.inr ⟨t.succ, Fin.succ_ne_zero t⟩) = rightLabel t) →
      Nonempty (OneNodeCutGluing Y (Fin.last I.card) 0 e f g p) →
      ∀ (K : CH[X] →ₗ[ℚ] CH[X'] →ₗ[ℚ] CH[M]),
      (∀ (u v : ℤ) (α : rationalChowGroup X.X u) (η : rationalChowGroup X'.X v),
        K (DirectSum.lof ℚ ℤ _ u α) (DirectSum.lof ℚ ℤ _ v η) =
          DirectSum.lof ℚ ℤ _ _ (chowProperPushforward ℂ _ hQ hM p hp
            (refinedGysin hW hT hP ι test N reg (u+v)
              ((bigJFixed_chow_product hX hX' hP x y prod u v).exists.choose α η)))) →
      ∀ (E : StackFiniteLocallyFreeModule (schemeStack Y.scheme)) (rE : ℕ)
        (hr : ∀ x t, (E.pullback x).rank t = rE),
      (∀ x, V.rank x = rE) →
      Nonempty ((SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
        (stackFiniteLocallyFree_toEtale E) ≅ (normalChartEtaleModule Y.scheme).obj V.obj) →
      let J := fun (n : ℕ) (β : H₂(Y)) (t : ℕ) =>
        stableMapIndexChernCharacterTotal n β ((normalChartEtaleModule Y.scheme).obj V.obj)
          (SchemeEtaleZariski.zariskiEtaleModule_isFiniteLocallyFree Y.scheme V) t
      ∀ t : ℕ, 0 < t → ∀ (a : CH[X]) (b : CH[X']), J (s+1) (δ+δ₂) t (K a b) =
        K (J (I.card+1) δ t a) b + K a (J (Iᶜ.card+2) δ₂ t b) -
          K a (NC Y (Iᶜ.card+2) δ₂ 0 E rE hr t b) := by
  intro π L R a b W wl r T inc X B M N i j ll rr hX hB hM P hP x y prod hT hW test ι reg
    Q hQ u v f g p hp e he hf hglue K hK E d hd hv iso J k hk
  obtain ⟨UL, UR, A, D, norm⟩ :=
    qrrFlowGRRCutNormalization Y hQ f g p hp hglue.some E d hd V iso.some
  let F := (normalChartEtaleModule Y.scheme).obj V.obj
  let hF := SchemeEtaleZariski.zariskiEtaleModule_isFiniteLocallyFree Y.scheme V
  have hom (c d' : ℤ) (α : rationalChowGroup X.X c) (η : rationalChowGroup B.X d') :
      let l := DirectSum.lof ℚ ℤ (fun n => rationalChowGroup X.X n) c α
      let r := DirectSum.lof ℚ ℤ (fun n => rationalChowGroup B.X n) d' η
      J (s+1) (δ+δ₂) k (K l r) = K (J (I.card+1) δ k l) r +
        K l (J (Iᶜ.card+2) δ₂ k r) - K l (NC Y (Iᶜ.card+2) δ₂ 0 E d hd k r) := by
    let w := refinedGysin hW hT hP ι test N reg (c+d')
      ((bigJFixed_chow_product hX hB hP x y prod c d').exists.choose α η)
    have cl := qrrMatchCapLeft hX hB hP x y prod hW hT ι test N reg hM p hp c d' α η k
    have cr := qrrMatchCapRight hX hB hP x y prod hW hT ι test N reg hM p hp c d' α η k
    dsimp only [J]
    rw [hK, stableMapIndexChernCharacterTotal_lof, stableMapIndexChernCharacterTotal_lof,
      stableMapIndexChernCharacterTotal_lof, qrrFlowGRRNodeCap_lof,
      stableMapIndexChernCharacter_eq UL F hF A k c,
      stableMapIndexChernCharacter_eq UR F hF D k d', A.chernCharacter_def, D.chernCharacter_def]
    simp only [LinearMap.sub_apply, map_sub]
    have hn := congrArg (DirectSum.lof ℚ ℤ (fun n => rationalChowGroup M.X n)
      (c+d'-(N : ℤ)-(k : ℤ))) (norm k (c+d'-(N : ℤ)) w)
    simp only [map_sub, map_add, w] at hn
    let ev := (evaluationProductMorphism Y (Iᶜ.card+2) δ₂).left
    let G := stackFiniteLocallyFree_pullback (schemeStackMap b.left) E
    have hG := stackFiniteLocallyFree_pullback_rank (schemeStackMap b.left) E d hd
    refine hn.symm.trans ?_
    refine congrArg₂ (· - ·) ?_ ((cr (stackFiniteLocallyFree_pullback ev G) d
      (stackFiniteLocallyFree_pullback_rank ev G d hG)).trans (hK _ _ _ _).symm)
    rw [add_sub_assoc]
    exact congrArg₂ (· + ·)
      (congrArg₂ (· - ·) ((cl A.EA A.rankA A.rank_A).trans (hK _ _ _ _).symm)
        ((cl A.EB A.rankB A.rank_B).trans (hK _ _ _ _).symm))
      (congrArg₂ (· - ·) ((cr D.EA D.rankA D.rank_A).trans (hK _ _ _ _).symm)
        ((cr D.EB D.rankB D.rank_B).trans (hK _ _ _ _).symm))
  intro z t
  induction z using DirectSum.induction_on with
  | zero => simp
  | add z z' hz hz' =>
    simp only [map_add, LinearMap.add_apply, hz, hz']
    abel
  | of c α =>
    induction t using DirectSum.induction_on with
    | zero => simp
    | add t t' ht ht' =>
      simp only [map_add, ht, ht']
      abel
    | of d' η => exact hom c d' α η

end HodgeAtoms
