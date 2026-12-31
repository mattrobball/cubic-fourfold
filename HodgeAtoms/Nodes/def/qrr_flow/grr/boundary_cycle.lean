module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.evaluation_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chow_product
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_proper
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.schemePowerProjTop

public import HodgeAtoms.Nodes.«def».qrr_flow.grr.marking_formula
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_gluing
public noncomputable section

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

/-- An ordered node, with the output on the right. The two cotangent powers
and the character at the common point act before diagonal matching. -/
def qrrFlowGRRBoundaryCycle (Y : SmoothProjectiveComplexVariety)
    (β δ δ₂ : H₂(Y)) {s : ℕ} (I : Finset (Fin s))
    (E : StackFiniteLocallyFreeModule (schemeStack Y.scheme)) (rE : ℕ)
    (hr : ∀ x t, (E.pullback x).rank t = rE) (l a₁ a₂ : ℕ)
    (z : CH[stableMapDMRealization Y (s+1) β]) : Prop :=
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
      z = DirectSum.lof ℚ ℤ _ _ (chowProperPushforward ℂ _ hQ hM p hp matched)

end HodgeAtoms
