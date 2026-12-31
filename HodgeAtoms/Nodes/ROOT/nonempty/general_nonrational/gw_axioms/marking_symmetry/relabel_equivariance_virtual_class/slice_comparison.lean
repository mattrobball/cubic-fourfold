module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.data_of_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.point_cast
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.coherent_slice_comparison

import HodgeAtoms.Nodes.«def».stack_layer.stack_over.slice_of_stack_over_hom.api
public noncomputable section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

set_option cleanup.letToHave false in
/-- Extend a comparison on the two slice legs to relabeling data on the given absolute lift. -/
theorem relabelDataOfSliceComparison
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (σ : Equiv.Perm (Fin n)) :
    let S : Scheme.{0} := Spec (.of ℂ)
    letI := degreeStableMapProperty_isClosed Y n β
    let P := degreeStableMapProperty Y n β
    let M₀ := P.fullsubcategory
    let B₀ := prestableCurveStack n S
    let C := universalPrestableCurve.{0} n
    let C₀ := C.over S
    let q₀ := C.projectionOver S
    let pLarge := degreeForgetfulMorphism Y n β
    let qLarge := liftStrongTrans.{1} q₀ ≫ markedCurveStackLiftToFamilies n S
    let U₀ := tautologicalCurve Y n β
    let abs : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ LocallyDiscrete Scheme.{0}ᵒᵖ :=
      (Over.forget S).op.toPseudofunctor
    let Mabs : SchPseudofunctor.{0} := sliceExtension M₀
    let Babs : SchPseudofunctor.{0} := sliceExtension B₀
    let Cabs : SchPseudofunctor.{0} := sliceExtension C₀
    ∀ (p₀ : M₀ ⟶ B₀)
      (mp : liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n S ≅ pLarge),
    ∀ (hBG : ∀ T : (Over S)ᵒᵖ, IsGroupoid (B₀.obj ⟨T⟩))
      (hBS : B₀.IsStack (Scheme.fppfTopology.over S))
      (hCG : ∀ T : (Over S)ᵒᵖ, IsGroupoid (C₀.obj ⟨T⟩))
      (hCS : C₀.IsStack (Scheme.fppfTopology.over S)),
    let B := (StackOver.ofSlice B₀ hBG hBS).X
    let C' := (StackOver.ofSlice C₀ hCG hCS).X
    ∀ (iM : M₀ ⟶ abs.comp Mabs)
      (iB : B₀ ⟶ abs.comp Babs)
      (iC : C₀ ⟶ abs.comp Cabs)
      (p : Mabs ⟶ Babs)
      (q : Cabs ⟶ Babs)
      (ip : iM ≫ abs.whiskerLeft p ≅ p₀ ≫ iB)
      (iq : iC ≫ abs.whiskerLeft q ≅ q₀ ≫ iB),
    IsSliceInclusion.{1, 0, 0, 1} M₀ iM →
    IsSliceInclusion.{1, 0, 0, 1} B₀ iB →
    IsSliceInclusion.{1, 0, 0, 1} C₀ iC →
    let U := TauCeti.Stack.twoFiberProduct p q
    let π := TauCeti.Stack.twoFiberProduct.fst p q
    let p' := TauCeti.Stack.twoFiberProduct.snd p q
    let comm := twoFibreProductComm p q
    let π₀ : U₀.1 ⟶ M₀.comp catULift.{1} := U₀.2
    let p₀' : U₀.1 ⟶ C₀.comp catULift.{1} := TauCeti.Stack.twoFiberProduct.snd.{0, 1, 0, 1} pLarge qLarge
    let U₀abs := sliceExtension U₀.1
    ∀ (iU : U₀.1 ⟶ abs.comp U₀abs)
      (eAbs : U₀abs ⟶ U.comp catULift.{1}),
      let leftπ := iU ≫ abs.whiskerLeft (eAbs ≫ liftStrongTrans.{1} π)
      let rightπ := π₀ ≫ liftStrongTrans.{1} iM
      let leftp' := iU ≫ abs.whiskerLeft (eAbs ≫ liftStrongTrans.{1} p')
      let rightp' := p₀' ≫ liftStrongTrans.{1} iC
      ∀ (eπ : ∀ T, leftπ.app T ≅ rightπ.app T)
        (ep' : ∀ T, leftp'.app T ≅ rightp'.app T),
    IsSliceInclusion.{1, 0, 1, 1} U₀.1 iU →
    (∀ T : Scheme.{0}, (eAbs.app ⟨op T⟩).toFunctor.IsEquivalence) →
    let cell :=
      ∀ (T : Over S) (x : U₀.1.obj ⟨op T⟩),
        let t := (⟨op T⟩ : LocallyDiscrete (Over S)ᵒᵖ)
        let b := (⟨op T.left⟩ : LocallyDiscrete Scheme.{0}ᵒᵖ)
        let y : U.obj b := (eAbs.app b).toFunctor.obj ((iU.app t).toFunctor.obj x)
        ∃ m : (p₀.app t).toFunctor.obj x.fst ≅ (q₀.app t).toFunctor.obj x.snd,
          ((markedCurveStackLiftToFamilies n S).app t).toFunctor.map (ULiftHom.up.map m.hom) =
            (mp.hom.as.app t).toNatTrans.app x.fst ≫ x.iso.hom ∧
          (comm.hom.as.app b).toNatTrans.app y ≫
              (q.app b).toFunctor.map ((ep' t).hom.toNatTrans.app x).down ≫
              (iq.hom.as.app t).toNatTrans.app x.snd =
            (p.app b).toFunctor.map ((eπ t).hom.toNatTrans.app x).down ≫
              (ip.hom.as.app t).toNatTrans.app x.fst ≫ (iB.app t).toFunctor.map m.hom
    cell →
    ∀ (pM : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
      (qC : StackInGroupoids.Hom C' B), HEq pM p → HEq qC q →
    ∀ (hV : U = TauCeti.Stack.twoFiberProduct pM qC)
      (eM : U₀abs ⟶ (TauCeti.Stack.twoFiberProduct pM qC).comp catULift.{1}),
      eM = cast (congrArg (fun V : SchPseudofunctor.{0} => U₀abs ⟶ V.comp catULift.{1}) hV) eAbs →
    ∀ F : StackInGroupoids.Hom (twoFibreProductStack pM qC) (schemeStack Y.scheme),
      IsUniversalStableMapTargetAbsoluteLift.onComparison Y n β pM qC iU eM F →
      Nonempty (StableMapRelabelingData Y n β σ (B := B) (C := C') (StackOver.ofSlice B₀ hBG hBS).toBase
        (StackOver.ofSlice C₀ hCG hCS).toBase pM qC F (twoFibreProductComm pM qC)) := by
  intro S P M₀ B₀ C C₀ q₀ pLarge qLarge U₀ abs Mabs Babs Cabs
    p₀ mp hBG hBS hCG hCS B C' iM iB iC p q ip iq hM hB hC U π p' comm π₀ p₀' U₀abs iU eAbs
    leftπ rightπ leftp' rightp' eπ ep' hU he cell hc pM qC hpM hqC hV eM heM F hF
  let b := (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft (markedCurveStackReindex.{0} n σ)
  let c := (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft (curvePseudofunctorReindex.{0} n σ)
  let Bm := StackOver.ofSliceMap (F := prestableCurveStack n (Spec (.of ℂ))) (H := prestableCurveStack n (Spec (.of ℂ))) hBG hBG hBS hBS b
  let Cm := StackOver.ofSliceMap (F := (universalPrestableCurve.{0} n).over (Spec (.of ℂ))) (H := (universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCG hCS hCS c
  have lift {G : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ ⥤ᵖ Cat.{0, 1}}
      (g : ∀ U, IsGroupoid (G.obj ⟨U⟩))
      (s : G.IsStack (Scheme.fppfTopology.over (Spec (.of ℂ)))) (a : G ⟶ G) :
      IsCoherentSliceComparison
        (StackOver.ofSlice_toSchPseudofunctor g s)
        (StackOver.ofSlice_toSchPseudofunctor g s)
        a (StackOver.ofSliceMap g g s s a).left :=
    StackOver.ofSliceMap_sliceComparison g g s s a
  have ht := relabelSlicePointTransport_cast Y n β σ p₀ mp iM iB iC p q ip iq
    hM hB hC iU eAbs eπ ep' hc
    (stableMapDMRealization Y n β).X.toSchPseudofunctor
    (degreeForgetfulMorphism_realization Y n β).symm _ _
    (StackOver.ofSlice_toSchPseudofunctor (F := prestableCurveStack n (Spec (.of ℂ))) hBG hBS)
    (StackOver.ofSlice_toSchPseudofunctor (F := (universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCS)
    _ _ _
    (stableMapRelabelingMorphism_isCoherentSliceComparison Y n β σ)
    (lift (G := prestableCurveStack n (Spec (.of ℂ))) hBG hBS
      ((Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft (markedCurveStackReindex.{0} n σ)))
    (lift (G := (universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCS
      ((Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft (curvePseudofunctorReindex.{0} n σ))) pM qC hpM hqC hV eM heM he
  have data := stableMapRelabelingDataOfPointTransport Y n β σ
    (B := (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).X)
    (C := (StackOver.ofSlice ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCS).X)
    (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).toBase
    (StackOver.ofSlice ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCS).toBase pM qC F Bm Cm (prestableCurveRelabel_isFiberwiseEquiv n σ (Spec (.of ℂ)) hBG hBS)
    (universalPrestableCurveRelabel_isFiberwiseEquiv n σ (Spec (.of ℂ)) hCG hCS)
    iU eM hF hU ht.1 ht.2
  exact data

end HodgeAtoms.Stack
