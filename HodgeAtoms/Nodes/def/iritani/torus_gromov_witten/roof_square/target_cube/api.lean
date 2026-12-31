module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.target_base
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.proj_fibre.api
import all HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.reindex_curve.api
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.forget_base.api

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Construct the comparison of the target maps from the comparison of families on the slices. -/

theorem mixedTargetCube_of_slice {B S : Scheme.{0}} (b : B ⟶ S)
    (Y : Over B) (Z : Over S) (u : Y.left ⟶ Z.left) (n : ℕ)
    {M₂ M₁ : SchPseudofunctor.{0}}
    (P : M₂ ⟶ sliceExtension (stableMapSlicePseudofunctor Y.hom n))
    (Q : M₁ ⟶ sliceExtension (stableMapSlicePseudofunctor Z.hom n))
    (p : stableMapSlicePseudofunctor Y.hom n ⟶ prestableCurveStack n B)
    (q : stableMapSlicePseudofunctor Z.hom n ⟶ prestableCurveStack n S)
    (mp : liftStrongTrans.{1} p ≫ markedCurveStackLiftToFamilies n B ≅ forgetfulMorphism Y.hom n)
    (mq : liftStrongTrans.{1} q ≫ markedCurveStackLiftToFamilies n S ≅ forgetfulMorphism Z.hom n) :
    let A := stableMapSlicePseudofunctor Y.hom n
    let D := stableMapSlicePseudofunctor Z.hom n
    let M := markedCurveStack.{0} n
    let C := universalPrestableCurve.{0} n
    let r := C.projectionOver B
    let s := C.projectionOver S
    let p' := sliceExtensionMap p
    let q' := sliceExtensionMap q
    let r' := sliceExtensionMap r
    let s' := sliceExtensionMap s
    ∀ (F : twoFiberProduct (P ≫ p') r' ⟶ (schemeStack Y.left).toSchPseudofunctor)
      (G : twoFiberProduct (Q ≫ q') s' ⟶ (schemeStack Z.left).toSchPseudofunctor),
      IsMixedStableMapTargetMap Y n P p mp F → IsMixedStableMapTargetMap Z n Q q mq G →
    ∀ (m : M₂ ⟶ M₁)
      (f : sliceExtension (stableMapSlicePseudofunctor Y.hom n) ⟶
        sliceExtension (stableMapSlicePseudofunctor Z.hom n))
      (c : sliceExtension (C.over B) ⟶ sliceExtension (C.over S))
      (g : sliceExtension (prestableCurveStack n B) ⟶ sliceExtension (prestableCurveStack n S))
      (_l : m ≫ Q ≅ P ≫ f)
      (a : A ⟶ (Over.map b).op.toPseudofunctor.comp D)
      (γ : a ≫ reindexSliceToRestriction b q ≅ p)
      (_hγ : ∀ (T : Over B) (x : A.obj ⟨op T⟩),
        let y := (a.app ⟨op T⟩).toFunctor.obj x
        ∃ w : y.obj.of.obj.curve.total ⟶ x.obj.of.obj.curve.total,
          HEq ((MarkedCurveSections.familyHom ((γ.hom.as.app ⟨op T⟩).toNatTrans.app x)).left.hom ≫
            ((mp.hom.as.app ⟨op T⟩).toNatTrans.app x).hom.iso.hom.1.left.hom)
            (((mq.hom.as.app ⟨op ((Over.map b).obj T)⟩).toNatTrans.app y).hom.iso.hom.1.left.hom ≫
              yoneda.map w) ∧
          y.obj.of.obj.map ≫ pullback.fst Z.hom ((Over.map b).obj T).hom =
            w ≫ x.obj.of.obj.map ≫ pullback.fst Y.hom T.hom ≫ u)
      {i : A ⟶ (Over.forget B).op.toPseudofunctor.comp (sliceExtension A)}
      (_hi : IsSliceInclusion.{1,0,0,1} A i)
      {k : D ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension D)}
      (_hk : IsSliceInclusion.{1,0,0,1} D k)
      {j : (prestableCurveStack n B) ⟶ (Over.forget B).op.toPseudofunctor.comp (sliceExtension (prestableCurveStack n B))}
      (_hj : IsSliceInclusion.{1,0,0,1} (prestableCurveStack n B) j)
      {o : (prestableCurveStack n S) ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension (prestableCurveStack n S))}
      (_ho : IsSliceInclusion.{1,0,0,1} (prestableCurveStack n S) o)
      {iC : (C.over B) ⟶ (Over.forget B).op.toPseudofunctor.comp (sliceExtension (C.over B))}
      (_hiC : IsSliceInclusion.{1,0,0,1} (C.over B) iC)
      {kC : (C.over S) ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension (C.over S))}
      (_hkC : IsSliceInclusion.{1,0,0,1} (C.over S) kC)
      (_α : i ≫ (Over.forget B).op.toPseudofunctor.whiskerLeft f ≅ a ≫ reindexSliceToRestriction b k)
      (_β : j ≫ (Over.forget B).op.toPseudofunctor.whiskerLeft g ≅ reindexSliceRestriction b M _ o)
      (_αC : iC ≫ (Over.forget B).op.toPseudofunctor.whiskerLeft c ≅
        reindexSliceRestriction b C.data.curve _ kC),
      ∃ (E : m ≫ Q ≫ q' ≅ (P ≫ p') ≫ g) (d : c ≫ s' ≅ r' ≫ g),
        Nonempty (twoFiberProductCubeMap (Q ≫ q') s' (P ≫ p') r' m c g E d ≫ G ≅
          F ≫ schemeStackMap u) := by
  intro A D M C r s p' q' r' s' F G hF hG m f c g l a γ hγ i hi k hk j hj o ho iC hiC kC hkC α β αC
  refine (sliceExtensionMap_reindex_fibre b M a p q γ hi hj hk ho f g α β).elim fun e he => ?_
  refine (sliceExtensionProjection_reindex_fibre b M C.data.curve C.data.projection
    hiC hj hkC ho c g αC β).elim fun d hd => ?_
  refine (mixedForgetful_paste m f g P Q p' q' l e).elim fun E hE => ?_
  refine ⟨E, d, isMixedStableMapTargetMap_baseChange b Y Z u n P Q p q mp mq F G hF hG
    m f c g l e d E hE ?_⟩
  intro T v
  refine ⟨changeSliceFibreIso b M hj ho β T v, ?_, hd T v⟩
  intro x
  refine (he T v x).elim fun I hI => hI.elim fun δ hδ => ?_
  refine (hγ (Over.mk v) x).elim fun w hw => ?_
  refine ⟨(a.app ⟨op (Over.mk v)⟩).toFunctor.obj x, I, δ, w, hδ.2, ?_, hw.2⟩
  have h := eq_of_heq hδ.1
  erw [h]
  exact eq_of_heq hw.1

end HodgeAtoms.Stack
