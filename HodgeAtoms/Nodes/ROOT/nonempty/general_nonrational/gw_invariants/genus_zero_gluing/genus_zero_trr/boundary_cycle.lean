module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.evaluation_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chow_product
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_proper
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.schemePowerProjTop

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

open Stack

set_option backward.isDefEq.respectTransparency false

/-- A single labelled boundary contribution before insertion of descendant
powers. The matching is a refined pullback on the product of the map stacks.
The proper map to the uncut stack respects evaluations and the surviving
cotangent lines. No identity involving a sum of boundary terms is imposed. -/
@[blueprint "HodgeAtoms.trrBoundaryCycle"]
def trrBoundaryCycle (Y : SmoothProjectiveComplexVariety)
    (β δ : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {s : ℕ} (I : Finset (Fin s))
    (z : ∀ m : ℤ, rationalChowGroup (stableMapDMRealization Y (s + 3) β).X m) : Prop :=
  let π (n : ℕ) (r : Fin n) : schemePower Y.over n ⟶ Y.over :=
    Over.homMk (WidePullback.π (fun _ : Fin n => Y.over.hom) r)
      (WidePullback.π_arrow (fun _ : Fin n => Y.over.hom) r)
  let L := schemePower Y.over (I.card + 2)
  let R := schemePower Y.over (Iᶜ.card + 3)
  let a := π _ (Fin.last (I.card + 1))
  let b := π (Iᶜ.card + 3) 0
  let W := Over.mk (pullback.fst a.left b.left ≫ (a.left ≫ Y.over.hom))
  let l : W ⟶ L := Over.homMk (pullback.fst a.left b.left)
    (by change _ ≫ L.hom = _ ≫ a.left ≫ _; rw [Over.w])
  let r : W ⟶ R := Over.homMk (pullback.snd a.left b.left)
    (by change _ ≫ R.hom = _ ≫ a.left ≫ _; rw [← Category.assoc, pullback.condition, Category.assoc, Over.w])
  let tail (t : Fin s) : W ⟶ Y.over :=
    if h : t ∈ I then l ≫ π _ (((I.orderIsoOfFin rfl).symm ⟨t, h⟩).succ.castSucc)
    else r ≫ π _ (((Iᶜ.orderIsoOfFin rfl).symm ⟨t, Finset.mem_compl.mpr h⟩).succ.succ.succ)
  let q := schemePowerLift Y.over _ (Fin.cons (l ≫ π _ 0)
    (Fin.cons (r ≫ π _ 1) (Fin.cons (r ≫ π _ 2) tail)))
  let T := Over.mk (pullback.fst L.hom R.hom ≫ L.hom)
  let inc : W.left ⟶ T.left := pullback.lift l.left r.left (by rw [Over.w, Over.w])
  let X := stableMapDMRealization Y (I.card + 2) δ
  let X' := stableMapDMRealization Y (Iᶜ.card + 3) (β - δ)
  let M := stableMapDMRealization Y (s + 3) β
  let N := TopologicalSpace.dim Y.over.left
  let i := descendantCycleDim Y (I.card + 2) (fun _ => 0) δ
  let j := descendantCycleDim Y (Iᶜ.card + 3) (fun _ => 0) (β - δ)
  let line (n : ℕ) (γ : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
      (h : IsDeligneMumford (stableMapDMRealization Y n γ).X) (t : Fin n) :=
    stableMapPsiPowerCotangentModule Y n γ h (chosenStableMapMarkedCotangentPresentation Y n γ h) t
  let leftLabel : Fin (I.card + 1) → Fin (s + 3) :=
    Fin.cons 0 (fun t => (I.orderEmbOfFin rfl t).succ.succ.succ)
  let rightLabel : Fin (Iᶜ.card + 2) → Fin (s + 3) :=
    Fin.cons 1 (Fin.cons 2 (fun t => (Iᶜ.orderEmbOfFin rfl t).succ.succ.succ))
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
        x.left ≫ (evaluationProductMorphism Y (I.card + 2) δ).left) ∧
    Nonempty ((test.left ≫ schemeStackMap (pullback.snd L.hom R.hom) :
      P.X.toSchPseudofunctor ⟶ (schemeStack R.left).toSchPseudofunctor) ≅
        y.left ≫ (evaluationProductMorphism Y (Iᶜ.card + 3) (β-δ)).left) ∧
    let Q := StackOver.twoFibreProduct test ι
    let hQ := twoFibreProduct_dmFiniteType hW hT hP ι test
    let u := StackOver.twoFibreProductFst test ι
    let v := StackOver.twoFibreProductSnd test ι
    let f : StackOver.Hom Q X := show Q.toOver ⟶ X.toOver from u ≫ x
    let g : StackOver.Hom Q X' := show Q.toOver ⟶ X'.toOver from u ≫ y
    let ext := (bigJFixed_chow_product hX hX' hP x y prod i j).exists.choose
    let matched := refinedGysin hW hT hP ι test N reg (i + j)
      (ext (virtualFundamentalClass Y (I.card + 2) δ i)
        (virtualFundamentalClass Y (Iᶜ.card + 3) (β - δ) j))
    ∃ (p : StackOver.Hom Q M) (hp : IsProperMorphismDMStacks hQ hM p),
      Nonempty ((p.left ≫ (evaluationProductMorphism Y (s + 3) β).left :
        Q.X.toSchPseudofunctor ⟶ (schemeStack (schemePower Y.over (s + 3)).left).toSchPseudofunctor) ≅
          v.left ≫ schemeStackMap q.left) ∧
      (∀ t, Nonempty (rationalSectionPullbackTarget p.left hQ.1 hM.1
          (line _ β hM.1 (leftLabel t)) ≅
        rationalSectionPullbackTarget f.left hQ.1 hX.1 (line _ δ hX.1 t.castSucc))) ∧
      (∀ t, Nonempty (rationalSectionPullbackTarget p.left hQ.1 hM.1
          (line _ β hM.1 (rightLabel t)) ≅
        rationalSectionPullbackTarget g.left hQ.1 hX'.1 (line _ (β-δ) hX'.1 t.succ))) ∧
      z = Pi.single (i + j - (N : ℤ)) (chowProperPushforward ℂ _ hQ hM p hp matched)

end HodgeAtoms
