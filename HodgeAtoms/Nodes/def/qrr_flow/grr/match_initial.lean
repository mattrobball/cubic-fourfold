module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_cycle
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.marking_cycle
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.branch_sum
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.cut_product
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_weight
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.matched_flow
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_weight.api
import HodgeAtoms.Nodes.«def».qrr_flow.grr.match_initial_aux
import HodgeAtoms.Nodes.«def».qrr_flow.psi_commute
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_psi_power_total.api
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

theorem matchInitialMarks {s : ℕ} (I : Finset (Fin s))
    (e : OneNodeMarks (Fin.last I.card) (0 : Fin (Iᶜ.card+2)) ≃ Fin (s+1))
    (leftLabel : Fin I.card → Fin (s+1)) (rightLabel : Fin (Iᶜ.card+1) → Fin (s+1))
    (heL : ∀ t : Fin I.card, e (.inl ⟨t.castSucc, (Fin.castSucc_lt_last t).ne⟩) = leftLabel t)
    (heR : ∀ t : Fin (Iᶜ.card+1), e (.inr ⟨t.succ, Fin.succ_ne_zero t⟩) = rightLabel t) :
    List.Perm (List.finRange (s+1)) (((List.finRange I.card).map leftLabel) ++
      ((List.finRange (Iᶜ.card+1)).map rightLabel)) := by
  have hinjL : Function.Injective leftLabel := by
    intro a b h
    rw [← heL a, ← heL b] at h
    have h2 := e.injective h
    simp only [Sum.inl.inj_iff, Subtype.mk.injEq] at h2
    exact Fin.castSucc_injective _ h2
  have hinjR : Function.Injective rightLabel := by
    intro a b h
    rw [← heR a, ← heR b] at h
    have h2 := e.injective h
    simp only [Sum.inr.inj_iff, Subtype.mk.injEq] at h2
    exact Fin.succ_injective _ h2
  have hdisj : List.Disjoint ((List.finRange I.card).map leftLabel)
      ((List.finRange (Iᶜ.card + 1)).map rightLabel) := by
    rw [List.disjoint_left]
    intro x hx hx2
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hx
    obtain ⟨u, -, hu⟩ := List.mem_map.mp hx2
    rw [← heL t, ← heR u] at hu
    exact (Sum.inl_ne_inr (e.injective hu).symm).elim
  have hnodup : (((List.finRange I.card).map leftLabel) ++
      ((List.finRange (Iᶜ.card + 1)).map rightLabel)).Nodup :=
    (List.Nodup.map hinjL (List.nodup_finRange _)).append
      (List.Nodup.map hinjR (List.nodup_finRange _)) hdisj
  have hmem : ∀ a : Fin (s + 1), a ∈ List.finRange (s + 1) ↔
      a ∈ ((List.finRange I.card).map leftLabel) ++
        ((List.finRange (Iᶜ.card + 1)).map rightLabel) := by
    intro a
    simp only [List.mem_finRange, true_iff, List.mem_append, List.mem_map, true_and]
    obtain ⟨x, rfl⟩ := e.surjective a
    rcases x with ⟨u, hu⟩ | ⟨u, hu⟩
    · obtain ⟨t, rfl⟩ := Fin.exists_castSucc_eq.mpr hu
      exact Or.inl ⟨t, (heL t).symm⟩
    · obtain ⟨t, rfl⟩ := Fin.exists_succ_eq.mpr hu
      exact Or.inr ⟨t, (heR t).symm⟩
  exact (List.perm_ext_iff_of_nodup (List.nodup_finRange _) hnodup).mpr hmem

theorem matchInitialFold (Y : SmoothProjectiveComplexVariety)
    (s : ℕ) (I : Finset (Fin s)) (δ δ₂ : H₂(Y))
    (k : Fin s → ℕ) (q₀ : ℕ)
    (E : StackFiniteLocallyFreeModule (schemeStack Y.scheme)) (rE : ℕ)
    (hr : ∀ x t, (E.pullback x).rank t = rE) (l a₁ a₂ : ℕ) :
  let X := stableMapDMRealization Y (I.card + 1) δ
  let X' := stableMapDMRealization Y (Iᶜ.card + 2) δ₂
  let M := stableMapDMRealization Y (s + 1) (δ+δ₂)
  let leftLabel : Fin I.card → Fin (s + 1) :=
    fun t => (I.orderEmbOfFin rfl t).castSucc
  let rightLabel : Fin (Iᶜ.card + 1) → Fin (s + 1) :=
    Fin.snoc (α := fun _ => Fin (s+1)) (fun t => (Iᶜ.orderEmbOfFin rfl t).castSucc) (Fin.last s)
  ∀ (K : CH[X] →ₗ[ℚ] CH[X'] →ₗ[ℚ] CH[M]) (z : CH[M]),
    List.Perm (List.finRange (s+1)) (((List.finRange I.card).map leftLabel) ++
      ((List.finRange (Iᶜ.card+1)).map rightLabel)) →
    (∀ t : Fin I.card, ∀ d a b, stableMapPsiPowerTotal Y _ (δ+δ₂) (leftLabel t) d (K a b) =
      K (stableMapPsiPowerTotal Y _ δ t.castSucc d a) b) →
    (∀ t : Fin (Iᶜ.card+1), ∀ d a b, stableMapPsiPowerTotal Y _ (δ+δ₂) (rightLabel t) d (K a b) =
      K a (stableMapPsiPowerTotal Y _ δ₂ t.succ d b)) →
    K (stableMapPsiPowerTotal Y _ δ (Fin.last I.card) a₁ (virtualFundamentalClass Y _ δ).classes)
      (NC Y (Iᶜ.card+2) δ₂ 0 E rE hr l
        (stableMapPsiPowerTotal Y _ δ₂ 0 a₂ (virtualFundamentalClass Y _ δ₂).classes)) = z →
      let leftB := Fin.snoc (α := fun _ => ℕ) (fun i => k (I.orderEmbOfFin rfl i)) a₁
      let rightB := Fin.cons (α := fun _ => ℕ) a₂ (Fin.snoc (α := fun _ => ℕ)
        (fun i => k (Iᶜ.orderEmbOfFin rfl i)) q₀)
      let bb := Fin.snoc (α := fun _ => ℕ) k q₀
      ((List.finRange (s+1)).map fun i => stableMapPsiPowerTotal Y (s+1) (δ+δ₂) i (bb i)).prod
        z =
        K (BC Y _ δ leftB) (NC Y _ δ₂ 0 E rE hr l (BC Y _ δ₂ rightB)) := by
  intro X X' M leftLabel rightLabel K z hpermIdx hl hr' hz leftB rightB bb
  have hbbL : ∀ t : Fin I.card, bb (leftLabel t) = k (I.orderEmbOfFin rfl t) := by
    intro t
    simp only [bb, leftLabel, Fin.snoc_castSucc]
  have hbbR : ∀ t : Fin (Iᶜ.card + 1), rightB t.succ = bb (rightLabel t) := by
    intro t
    refine Fin.lastCases ?_ (fun u => ?_) t <;>
      simp only [rightB, bb, rightLabel, Fin.cons_succ, Fin.snoc_castSucc, Fin.snoc_last]
  have hBCL : qrrFlowGRRBranchClass Y (I.card + 1) δ leftB =
      ((List.finRange I.card).map fun t => stableMapPsiPowerTotal Y (I.card + 1) δ t.castSucc
          (k (I.orderEmbOfFin rfl t))).prod
        (stableMapPsiPowerTotal Y (I.card + 1) δ (Fin.last I.card) a₁
          (virtualFundamentalClass Y (I.card + 1) δ).classes) := by
    rw [qrrFlowGRRBranchClass_eq, List.finRange_succ_last]
    simp only [List.map_append, List.map_map, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, Module.End.mul_apply, Function.comp_def, leftB,
      Fin.snoc_castSucc, Fin.snoc_last, mul_one]
  have hBCR : qrrFlowGRRBranchClass Y (Iᶜ.card + 2) δ₂ rightB =
      stableMapPsiPowerTotal Y (Iᶜ.card + 2) δ₂ 0 a₂
        (((List.finRange (Iᶜ.card + 1)).map fun t =>
            stableMapPsiPowerTotal Y (Iᶜ.card + 2) δ₂ t.succ (rightB t.succ)).prod
          (virtualFundamentalClass Y (Iᶜ.card + 2) δ₂).classes) := by
    rw [qrrFlowGRRBranchClass_eq, List.finRange_succ]
    simp only [List.map_cons, List.map_map, List.prod_cons, Module.End.mul_apply,
      Function.comp_def, rightB, Fin.cons_succ, Fin.cons_zero]
  let ops := (List.finRange (Iᶜ.card+1)).map fun t =>
    stableMapPsiPowerTotal Y (Iᶜ.card+2) δ₂ t.succ (rightB t.succ)
  have hc : Commute (NC Y (Iᶜ.card+2) δ₂ 0 E rE hr l *
      stableMapPsiPowerTotal Y (Iᶜ.card+2) δ₂ 0 a₂) ops.prod := by
    apply Commute.list_prod_right
    intro a ha
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp ha
    exact (qrrFlowGRRNodeCap_commute_psiTotal Y _ δ₂ 0 E rE hr l t.succ _).mul_left
      (stableMapPsiPowerTotal_commute Y _ δ₂ 0 t.succ a₂ _)
  have hc' := LinearMap.congr_fun hc.eq (virtualFundamentalClass Y (Iᶜ.card+2) δ₂).classes
  simp only [Module.End.mul_apply, ops] at hc'
  have hpair : ((List.finRange (s + 1)).map fun i =>
      stableMapPsiPowerTotal Y (s + 1) (δ + δ₂) i (bb i)).Pairwise Commute := by
    have hgen : ∀ l : List (Fin (s + 1)), (l.map fun i =>
        stableMapPsiPowerTotal Y (s + 1) (δ + δ₂) i (bb i)).Pairwise Commute := by
      intro l
      induction l with
      | nil => exact List.Pairwise.nil
      | cons a l ih =>
        rw [List.map_cons, List.pairwise_cons]
        constructor
        · intro b hb
          obtain ⟨c, -, rfl⟩ := List.mem_map.mp hb
          exact stableMapPsiPowerTotal_commute Y (s + 1) (δ + δ₂) a c (bb a) (bb c)
        · exact ih
    exact hgen _
  have hprodEq : ((List.finRange (s + 1)).map fun i =>
        stableMapPsiPowerTotal Y (s + 1) (δ + δ₂) i (bb i)).prod =
      (((List.finRange I.card).map fun t =>
          stableMapPsiPowerTotal Y (s + 1) (δ + δ₂) (leftLabel t)
            (k (I.orderEmbOfFin rfl t))).prod) *
        (((List.finRange (Iᶜ.card + 1)).map fun t =>
            stableMapPsiPowerTotal Y (s + 1) (δ + δ₂) (rightLabel t)
              (rightB t.succ)).prod) := by
    rw [(hpermIdx.map (fun i => stableMapPsiPowerTotal Y (s+1) (δ+δ₂) i (bb i))).prod_eq' hpair,
      List.map_append, List.prod_append, List.map_map, List.map_map]
    simp only [Function.comp_def, hbbL, ← hbbR]
  rw [hBCL, hBCR, hc', matchInitialProdLeft K
    (fun t : Fin I.card => stableMapPsiPowerTotal Y _ δ t.castSucc)
    (fun t => stableMapPsiPowerTotal Y _ (δ+δ₂) (leftLabel t)) _ hl,
    matchInitialProdRight K (fun t : Fin (Iᶜ.card+1) => stableMapPsiPowerTotal Y _ δ₂ t.succ)
    (fun t => stableMapPsiPowerTotal Y _ (δ+δ₂) (rightLabel t)) _ hr', hz, hprodEq,
    Module.End.mul_apply]

theorem matchInitialTransport (Y : SmoothProjectiveComplexVariety) {s : ℕ} (I : Finset (Fin s)) (δ δ₂ : H₂(Y))
    {Wst Tst Pst : StackOver (Spec (.of ℂ))}
    (hW : IsSeparatedDMFiniteType Wst) (hT : IsSeparatedDMFiniteType Tst)
    (hP : IsSeparatedDMFiniteType Pst) (ι : StackOver.Hom Wst Tst)
    (test : StackOver.Hom Pst Tst) (N : ℕ)
    (reg : IsStackRegularClosedImmersionOfCodimension N ι.left)
    (hX : IsSeparatedDMFiniteType (stableMapDMRealization Y (I.card + 1) δ))
    (hX' : IsSeparatedDMFiniteType (stableMapDMRealization Y (Iᶜ.card + 2) δ₂))
    (hM : IsSeparatedDMFiniteType (stableMapDMRealization Y (s + 1) (δ + δ₂)))
    (x : StackOver.Hom Pst (stableMapDMRealization Y (I.card + 1) δ))
    (y : StackOver.Hom Pst (stableMapDMRealization Y (Iᶜ.card + 2) δ₂))
    (prod : IsTwoCartesian x.left y.left (stableMapDMRealization Y (I.card + 1) δ).toBase
      (stableMapDMRealization Y (Iᶜ.card + 2) δ₂).toBase)
    (hQ : IsSeparatedDMFiniteType (StackOver.twoFibreProduct test ι))
    (f : StackOver.Hom (StackOver.twoFibreProduct test ι)
      (stableMapDMRealization Y (I.card + 1) δ))
    (cell : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
      ((StackOver.twoFibreProductFst test ι).left.vcomp x.left) f.left))
    (g : StackOver.Hom (StackOver.twoFibreProduct test ι)
      (stableMapDMRealization Y (Iᶜ.card + 2) δ₂))
    (cellR : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
      ((StackOver.twoFibreProductFst test ι).left.vcomp y.left) g.left))
    (p : StackOver.Hom (StackOver.twoFibreProduct test ι)
      (stableMapDMRealization Y (s + 1) (δ + δ₂)))
    (hp : IsProperMorphismDMStacks hQ hM p)
    (K : CH[stableMapDMRealization Y (I.card + 1) δ] →ₗ[ℚ]
      CH[stableMapDMRealization Y (Iᶜ.card + 2) δ₂] →ₗ[ℚ]
      CH[stableMapDMRealization Y (s + 1) (δ + δ₂)])
    (hK : ∀ (u v : ℤ) (α : rationalChowGroup (stableMapDMRealization Y (I.card + 1) δ).X u)
        (η : rationalChowGroup (stableMapDMRealization Y (Iᶜ.card + 2) δ₂).X v),
      K (DirectSum.lof ℚ ℤ _ u α) (DirectSum.lof ℚ ℤ _ v η) =
        DirectSum.lof ℚ ℤ _ _ (chowProperPushforward ℂ _ hQ hM p hp
          (refinedGysin hW hT hP ι test N reg (u + v)
            ((bigJFixed_chow_product hX hX' hP x y prod u v).exists.choose α η))))
    (e : OneNodeMarks (Fin.last I.card) (0 : Fin (Iᶜ.card+2)) ≃ Fin (s+1))
    (leftLabel : Fin I.card → Fin (s+1)) (rightLabel : Fin (Iᶜ.card+1) → Fin (s+1))
    (heL : ∀ t : Fin I.card, e (.inl ⟨t.castSucc, (Fin.castSucc_lt_last t).ne⟩) = leftLabel t)
    (heR : ∀ t : Fin (Iᶜ.card+1), e (.inr ⟨t.succ, Fin.succ_ne_zero t⟩) = rightLabel t)
    (G : OneNodeCutGluing Y (Fin.last I.card) 0 e f g p) :
    (∀ t : Fin I.card, ∀ d a b, stableMapPsiPowerTotal Y _ (δ+δ₂) (leftLabel t) d (K a b) =
      K (stableMapPsiPowerTotal Y _ δ t.castSucc d a) b) ∧
    (∀ t : Fin (Iᶜ.card+1), ∀ d a b, stableMapPsiPowerTotal Y _ (δ+δ₂) (rightLabel t) d (K a b) =
      K a (stableMapPsiPowerTotal Y _ δ₂ t.succ d b)) := by
  constructor
  · exact matchInitialExtendLeft (X := SM Y (I.card+1) δ) (X' := SM Y (Iᶜ.card+2) δ₂)
      (M := SM Y (s+1) (δ+δ₂)) K
      (fun t : Fin I.card => stableMapPsiPowerTotal Y _ δ t.castSucc)
      (fun t => stableMapPsiPowerTotal Y _ (δ+δ₂) (leftLabel t))
      (fun t d a α b η => matchInitialSlideLeftPower Y I δ δ₂ hW hT hP ι test N reg
        hX hX' hM x y prod hQ f cell
        p hp K hK t (leftLabel t) (matchInitialLineLeft Y I δ δ₂ (e := e) (lab := leftLabel) heL (f := f) (g := g) (p := p) G hQ.1 hX.1 hM.1 t)
        d a b α η)
  · exact matchInitialExtendRight (X := SM Y (I.card+1) δ) (X' := SM Y (Iᶜ.card+2) δ₂)
      (M := SM Y (s+1) (δ+δ₂)) K
      (fun t : Fin (Iᶜ.card+1) => stableMapPsiPowerTotal Y _ δ₂ t.succ)
      (fun t => stableMapPsiPowerTotal Y _ (δ+δ₂) (rightLabel t))
      (fun t d a α b η => matchInitialSlideRightPower Y I δ δ₂ hW hT hP ι test N reg
        hX hX' hM x y prod hQ g cellR
        p hp K hK t (rightLabel t) (matchInitialLineRight Y I δ δ₂ (e := e) (lab := rightLabel) heR (f := f) (g := g) (p := p) G hQ.1 hX'.1 hM.1 t)
        d a b α η)

theorem qrrFlowGRRMatchInitial (Y : SmoothProjectiveComplexVariety)
    (s : ℕ) (I : Finset (Fin s)) (δ δ₂ : H₂(Y))
    (k : Fin s → ℕ) (q₀ : ℕ)
    (E : StackFiniteLocallyFreeModule (schemeStack Y.scheme)) (rE : ℕ)
    (hr : ∀ x t, (E.pullback x).rank t = rE) (l a₁ a₂ : ℕ) :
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
      let leftB := Fin.snoc (α := fun _ => ℕ) (fun i => k (I.orderEmbOfFin rfl i)) a₁
      let rightB := Fin.cons (α := fun _ => ℕ) a₂ (Fin.snoc (α := fun _ => ℕ)
        (fun i => k (Iᶜ.orderEmbOfFin rfl i)) q₀)
      let bb := Fin.snoc (α := fun _ => ℕ) k q₀
      ((List.finRange (s+1)).map fun i => stableMapPsiPowerTotal Y (s+1) (δ+δ₂) i (bb i)).prod
        (DirectSum.lof ℚ ℤ _ _ (chowProperPushforward ℂ _ hQ hM p hp matched)) =
        K (BC Y _ δ leftB) (NC Y _ δ₂ 0 E rE hr l (BC Y _ δ₂ rightB)) := by
  intro π L R a b W wl r T inc X X' M N i j leftLabel rightLabel
    hX hX' hM P hP x y prod hT hW test ι reg
  intro Q hQ u v f g D hD ev ch ext matched p hp e heL heR hglue K hK leftB rightB bb
  obtain ⟨G⟩ := hglue
  have slides := matchInitialTransport Y I δ δ₂ hW hT hP ι test N reg hX hX' hM x y prod hQ
    f ⟨@Iso.refl _ Pseudofunctor.StrongTrans.homCategory _⟩
    g ⟨@Iso.refl _ Pseudofunctor.StrongTrans.homCategory _⟩ p hp K hK e leftLabel rightLabel heL heR G
  refine matchInitialFold Y s I δ δ₂ k q₀ E rE hr l a₁ a₂ K _
    (matchInitialMarks I e leftLabel rightLabel heL heR) slides.1 slides.2 ?_
  · rw [matchInitialVirtualLoF Y _ δ, matchInitialVirtualLoF Y _ δ₂, stableMapPsiPowerTotal_lof,
      stableMapPsiPowerTotal_lof, qrrFlowGRRNodeCap_lof]
    exact hK (i - (a₁ : ℤ)) (j - (a₂ : ℤ) - (l : ℤ))
      (stableMapPsiPower Y (I.card+1) δ (Fin.last _) a₁ i (virtualFundamentalClass Y _ δ i))
      (ch (stableMapPsiPower Y (Iᶜ.card+2) δ₂ 0 a₂ j (virtualFundamentalClass Y _ δ₂ j)))

end HodgeAtoms
