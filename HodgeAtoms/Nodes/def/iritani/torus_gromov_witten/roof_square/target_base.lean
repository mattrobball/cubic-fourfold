module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.reindex_value
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.coordinate
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.slice_tests
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.target_point
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_target_map.api
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.target_map_iso

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Evaluate a cube on included families over a fixed test scheme. -/
theorem twoFiberProductCubeMap_reindex_slice {B S : Scheme.{0}} (b : B ⟶ S)
    {A : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    {D : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    (M N : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0,1}) (π : N ⟶ M)
    {M₂ M₁ : SchPseudofunctor.{0}} (P : M₂ ⟶ sliceExtension A) (Q : M₁ ⟶ sliceExtension D)
    (p : A ⟶ (Over.forget B).op.toPseudofunctor.comp M)
    (q : D ⟶ (Over.forget S).op.toPseudofunctor.comp M) {Z : Scheme.{0}} :
    let r := (Over.forget B).op.toPseudofunctor.whiskerLeft π
    let s := (Over.forget S).op.toPseudofunctor.whiskerLeft π
    let p' := sliceExtensionMap p
    let q' := sliceExtensionMap q
    let r' := sliceExtensionMap r
    let s' := sliceExtensionMap s
    ∀ (G : twoFiberProduct (Q ≫ q') s' ⟶ (schemeStack Z).toSchPseudofunctor)
      (m : M₂ ⟶ M₁)
      (f : sliceExtension A ⟶
        sliceExtension D)
      (c : sliceExtension ((Over.forget B).op.toPseudofunctor.comp N) ⟶ sliceExtension ((Over.forget S).op.toPseudofunctor.comp N))
      (g : sliceExtension (((Over.forget B).op.toPseudofunctor.comp M)) ⟶ sliceExtension (((Over.forget S).op.toPseudofunctor.comp M)))
      (l : m ≫ Q ≅ P ≫ f) (e : f ≫ q' ≅ p' ≫ g) (d : c ≫ s' ≅ r' ≫ g)
      (E : m ≫ Q ≫ q' ≅ (P ≫ p') ≫ g),
      (∀ T (z : M₂.obj T), (E.hom.as.app T).toNatTrans.app z =
        (q'.app T).toFunctor.map ((l.hom.as.app T).toNatTrans.app z) ≫
        (e.hom.as.app T).toNatTrans.app ((P.app T).toFunctor.obj z)) →
    ∀ (T : Scheme.{0}) (a : T ⟶ B) (x : A.obj ⟨op (Over.mk a)⟩)
      (z : M₂.obj ⟨op T⟩) (i : (P.app ⟨op T⟩).toFunctor.obj z ≅ (inclFibre T a).obj x)
      (t : ((Over.forget B).op.toPseudofunctor.comp N).obj ⟨op (Over.mk a)⟩)
      (α : (p.app ⟨op (Over.mk a)⟩).toFunctor.obj x ≅ (r.app ⟨op (Over.mk a)⟩).toFunctor.obj t),
        let j := inclFibre (F := ((Over.forget B).op.toPseudofunctor.comp M)) T a
        let k := inclFibre (F := ((Over.forget S).op.toPseudofunctor.comp M)) T (a ≫ b)
        ∀ (J : j ⋙ (g.app ⟨op T⟩).toFunctor ≅ k)
          (y : D.obj ⟨op (Over.mk (a ≫ b))⟩)
              (v : (f.app ⟨op T⟩).toFunctor.obj ((inclFibre T a).obj x) ≅
                (inclFibre T (a ≫ b)).obj y)
              (δ : (q.app ⟨op (Over.mk (a ≫ b))⟩).toFunctor.obj y ≅
                (p.app ⟨op (Over.mk a)⟩).toFunctor.obj x),
              (e.hom.as.app ⟨op T⟩).toNatTrans.app ((inclFibre T a).obj x) =
                (q'.app ⟨op T⟩).toFunctor.map v.hom ≫
                eqToHom (Functor.congr_obj (sliceMap_inclFibre_eq q T (a ≫ b)) y) ≫
                k.map δ.hom ≫ J.inv.app ((p.app ⟨op (Over.mk a)⟩).toFunctor.obj x) ≫
                (g.app ⟨op T⟩).toFunctor.map
                  (eqToHom (Functor.congr_obj (sliceMap_inclFibre_eq p T a) x).symm) →
            ∀ (j₁ : (c.app ⟨op T⟩).toFunctor.obj ((inclFibre T a).obj t) ≅
                (inclFibre (F := (Over.forget S).op.toPseudofunctor.comp N) T (a ≫ b)).obj t),
              (d.hom.as.app ⟨op T⟩).toNatTrans.app ((inclFibre T a).obj t) =
                (s'.app ⟨op T⟩).toFunctor.map j₁.hom ≫
                eqToHom (Functor.congr_obj (sliceMap_inclFibre_eq s T (a ≫ b)) t) ≫
                J.inv.app ((r.app ⟨op (Over.mk a)⟩).toFunctor.obj t) ≫
                (g.app ⟨op T⟩).toFunctor.map
                  (eqToHom (Functor.congr_obj (sliceMap_inclFibre_eq r T a) t).symm) →
        ∃ i' : (Q.app ⟨op T⟩).toFunctor.obj ((m.app ⟨op T⟩).toFunctor.obj z) ≅
            (inclFibre T (a ≫ b)).obj y,
          (((twoFiberProductCubeMap (Q ≫ q') s' (P ≫ p') r' m c g E d ≫ G).app ⟨op T⟩).toFunctor.obj
            ⟨z, (inclFibre T a).obj t, (p'.app ⟨op T⟩).toFunctor.mapIso i ≪≫
              eqToIso (Functor.congr_obj (sliceMap_inclFibre_eq p T a) x) ≪≫
              j.mapIso α ≪≫ eqToIso (Functor.congr_obj (sliceMap_inclFibre_eq r T a) t).symm⟩).down.as =
          ((G.app ⟨op T⟩).toFunctor.obj ⟨(m.app ⟨op T⟩).toFunctor.obj z,
            (inclFibre (F := (Over.forget S).op.toPseudofunctor.comp N) T (a ≫ b)).obj t,
            (q'.app ⟨op T⟩).toFunctor.mapIso i' ≪≫
            eqToIso (Functor.congr_obj (sliceMap_inclFibre_eq q T (a ≫ b)) y) ≪≫
            k.mapIso (δ ≪≫ α) ≪≫ eqToIso (Functor.congr_obj (sliceMap_inclFibre_eq s T (a ≫ b)) t).symm⟩).down.as := by
  intro r s p' q' r' s' G m f c g l e d E hE T a x z i t α j₀ k J y v δ he j hd
  let L := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp l ⟨op T⟩)).app z
  have hL : L.hom = (l.hom.as.app ⟨op T⟩).toNatTrans.app z := by
    simp only [L, Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
  exact twoFiberProductCubeMap_reindex_eq P Q p' q' s' r' m c f g e d E G T
    (inclFibre (F := ((Over.forget B).op.toPseudofunctor.comp M)) T a)
    (inclFibre (F := ((Over.forget S).op.toPseudofunctor.comp M)) T (a ≫ b)) J z
    ((inclFibre T a).obj x) ((inclFibre T (a ≫ b)).obj y)
    ((inclFibre (F := (Over.forget B).op.toPseudofunctor.comp N) T a).obj t) ((inclFibre (F := (Over.forget S).op.toPseudofunctor.comp N) T (a ≫ b)).obj t)
    ((p.app ⟨op (Over.mk a)⟩).toFunctor.obj x)
    ((q.app ⟨op (Over.mk (a ≫ b))⟩).toFunctor.obj y)
    ((r.app ⟨op (Over.mk a)⟩).toFunctor.obj t)
    L i v (eqToIso (Functor.congr_obj (sliceMap_inclFibre_eq p T a) x))
    (eqToIso (Functor.congr_obj (sliceMap_inclFibre_eq q T (a ≫ b)) y))
    (eqToIso (Functor.congr_obj (sliceMap_inclFibre_eq r T a) t))
    (eqToIso (Functor.congr_obj (sliceMap_inclFibre_eq s T (a ≫ b)) t))
    j δ α (by exact (hE _ z).trans (congrArg (fun w => (q'.app ⟨op T⟩).toFunctor.map w ≫ _) hL.symm)) he hd

/-- Compatibility of the universal evaluation with a change of base and
target, tested on included families with their specified curve maps. -/
theorem isMixedStableMapTargetMap_baseChange {B S : Scheme.{0}} (b : B ⟶ S)
    (Y : Over B) (Z : Over S) (u : Y.left ⟶ Z.left) (n : ℕ)
    {M₂ M₁ : SchPseudofunctor.{0}}
    (P : M₂ ⟶ sliceExtension (stableMapSlicePseudofunctor Y.hom n))
    (Q : M₁ ⟶ sliceExtension (stableMapSlicePseudofunctor Z.hom n))
    (p : stableMapSlicePseudofunctor Y.hom n ⟶ prestableCurveStack n B)
    (q : stableMapSlicePseudofunctor Z.hom n ⟶ prestableCurveStack n S)
    (mp : liftStrongTrans.{1} p ≫ markedCurveStackLiftToFamilies n B ≅ forgetfulMorphism Y.hom n)
    (mq : liftStrongTrans.{1} q ≫ markedCurveStackLiftToFamilies n S ≅ forgetfulMorphism Z.hom n) :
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
      (l : m ≫ Q ≅ P ≫ f) (e : f ≫ q' ≅ p' ≫ g) (d : c ≫ s' ≅ r' ≫ g)
      (E : m ≫ Q ≫ q' ≅ (P ≫ p') ≫ g),
      (∀ T (z : M₂.obj T), (E.hom.as.app T).toNatTrans.app z =
        (q'.app T).toFunctor.map ((l.hom.as.app T).toNatTrans.app z) ≫
        (e.hom.as.app T).toNatTrans.app ((P.app T).toFunctor.obj z)) →
      (∀ (T : Scheme.{0}) (a : T ⟶ B),
        let j := inclFibre (F := prestableCurveStack n B) T a
        let k := inclFibre (F := prestableCurveStack n S) T (a ≫ b)
        ∃ J : j ⋙ (g.app ⟨op T⟩).toFunctor ≅ k,
          (∀ x : (stableMapSlicePseudofunctor Y.hom n).obj ⟨op (Over.mk a)⟩,
            ∃ (y : (stableMapSlicePseudofunctor Z.hom n).obj ⟨op (Over.mk (a ≫ b))⟩)
              (v : (f.app ⟨op T⟩).toFunctor.obj ((inclFibre T a).obj x) ≅
                (inclFibre T (a ≫ b)).obj y)
              (δ : (q.app ⟨op (Over.mk (a ≫ b))⟩).toFunctor.obj y ≅
                (p.app ⟨op (Over.mk a)⟩).toFunctor.obj x)
              (w : y.obj.of.obj.curve.total ⟶ x.obj.of.obj.curve.total),
              (e.hom.as.app ⟨op T⟩).toNatTrans.app ((inclFibre T a).obj x) =
                (q'.app ⟨op T⟩).toFunctor.map v.hom ≫
                eqToHom (Functor.congr_obj (sliceMap_inclFibre_eq q T (a ≫ b)) y) ≫
                k.map δ.hom ≫ J.inv.app ((p.app ⟨op (Over.mk a)⟩).toFunctor.obj x) ≫
                (g.app ⟨op T⟩).toFunctor.map
                  (eqToHom (Functor.congr_obj (sliceMap_inclFibre_eq p T a) x).symm) ∧
              (MarkedCurveSections.familyHom δ.hom).left.hom ≫
                  ((mp.hom.as.app ⟨op (Over.mk a)⟩).toNatTrans.app x).hom.iso.hom.1.left.hom =
                ((mq.hom.as.app ⟨op (Over.mk (a ≫ b))⟩).toNatTrans.app y).hom.iso.hom.1.left.hom ≫
                  yoneda.map w ∧
              y.obj.of.obj.map ≫ pullback.fst Z.hom (a ≫ b) =
                w ≫ x.obj.of.obj.map ≫ pullback.fst Y.hom a ≫ u) ∧
          ∀ t : (C.over B).obj ⟨op (Over.mk a)⟩,
            ∃ h : (c.app ⟨op T⟩).toFunctor.obj ((inclFibre T a).obj t) ≅
                (inclFibre (F := C.over S) T (a ≫ b)).obj t,
              (d.hom.as.app ⟨op T⟩).toNatTrans.app ((inclFibre T a).obj t) =
                (s'.app ⟨op T⟩).toFunctor.map h.hom ≫
                eqToHom (Functor.congr_obj (sliceMap_inclFibre_eq s T (a ≫ b)) t) ≫
                J.inv.app ((r.app ⟨op (Over.mk a)⟩).toFunctor.obj t) ≫
                (g.app ⟨op T⟩).toFunctor.map
                  (eqToHom (Functor.congr_obj (sliceMap_inclFibre_eq r T a) t).symm)) →
      Nonempty (twoFiberProductCubeMap (Q ≫ q') s' (P ≫ p') r' m c g E d ≫ G ≅
        F ≫ schemeStackMap u) := by
  dsimp only
  intro F G hF hG m f c g l e d E hE h
  let C := universalPrestableCurve.{0} n
  let r := C.projectionOver B
  refine ⟨strongTransIsoSchemeStackOfObjEq fun T x => ?_⟩
  revert x
  apply twoFiberProduct_slice_ext P p r T
  intro a x z i t α
  refine (h T a).elim fun J hJ => ?_
  refine (hJ.1 x).elim fun y hy' => hy'.elim fun v hv => hv.elim fun δ hδ =>
    hδ.elim fun w hw' => ?_
  refine (hJ.2 t).elim fun j hd => ?_
  have H := twoFiberProductCubeMap_reindex_slice b (markedCurveStack.{0} n) C.data.curve
    C.data.projection P Q p q G m f c g l e d E hE T a x z i t α J y v δ hw'.1 j hd
  refine H.elim fun i' hi => ?_
  refine hi.trans ?_
  refine (hG.apply T (a ≫ b) y _ i' t (δ ≪≫ α)).trans ?_
  have h₁ := hF.apply T a x z i t α
  have h₂ := stableMapBaseChange_target_point δ α t.val.section_.hom _ _ w hw'.2.1
  refine Eq.trans ?_ (congrArg (· ≫ u) h₁.symm)
  dsimp only
  erw [hw'.2.2, ← Category.assoc _ w, h₂]
  simp only [Category.assoc]
  rfl

end HodgeAtoms.Stack
