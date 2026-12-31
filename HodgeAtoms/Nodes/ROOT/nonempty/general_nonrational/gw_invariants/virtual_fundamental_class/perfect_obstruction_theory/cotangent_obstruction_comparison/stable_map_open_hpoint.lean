module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.slice_lift
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension
public import HodgeAtoms.Nodes.def.stack_layer.slice_extension.fiber_core_public.g

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The pointwise formula attached to a space representation `R` of `p` along `t` says that the
map to `H` of a point of `R` is, on the total space of the pulled-back curve, the `liftCurveMap`
attached to any chosen slice lift of the represented moduli object. -/
theorem hpoint_apply_liftCurveMap
    {S Y : Scheme.{0}} (sY : Y ⟶ S) {n : ℕ}
    (P : (markedMapSlicePseudofunctor sY n).ObjectProperty) [P.IsClosedUnderMapObj]
    (p₀ : P.fullsubcategory ⟶ prestableCurveStack n S)
    (mp : liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n S ≅
      forgetfulMorphismOn P)
    {Cabs : SchPseudofunctor.{0}}
    (iM : P.fullsubcategory ⟶
      (Over.forget S).op.toPseudofunctor.comp (sliceExtension P.fullsubcategory))
    (iB : prestableCurveStack n S ⟶
      (Over.forget S).op.toPseudofunctor.comp (sliceExtension (prestableCurveStack n S)))
    (p : sliceExtension P.fullsubcategory ⟶ sliceExtension (prestableCurveStack n S))
    (q : Cabs ⟶ sliceExtension (prestableCurveStack n S))
    (bCurve : sliceExtension (prestableCurveStack n S) ⟶ markedCurveStack.{0} n)
    (ib : iB ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft bCurve ≅
      𝟙 (prestableCurveStack n S))
    (ip : iM ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft p ≅ p₀ ≫ iB)
    {T' : Scheme.{0}}
    (h' : (schemeStack T').toSchPseudofunctor ⟶ sliceExtension (prestableCurveStack n S))
    (_R' : SpaceRep q h')
    (R : SpaceRep p h')
    (H : Over (yoneda.obj T')) (j : R.space ⟶ H.left)
    (hj : j ≫ H.hom = R.toBase)
    (homRepresentation :
      let idT : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩ := ⟨⟨𝟙 T'⟩⟩
      let tCurve := h' ≫ bCurve
      let D := MarkedCurveSections.familyOf ((tCurve.app ⟨op T'⟩).toFunctor.obj idT)
      let tests := Over.post (X := T') (yoneda : Scheme.{0} ⥤ SchemePresheaf.{0})
      let d := D.space.hom.hom
      let g := SliceExtension.g ((h'.app ⟨op T'⟩).toFunctor.obj idT)
      let domains := tests ⋙ Over.pullback d ⋙ Over.map (d ≫ yoneda.map g)
      let target := Over.mk (yoneda.map sY)
      tests.op ⋙ yoneda.obj H ≅ domains.op ⋙ yoneda.obj target)
    (hpoint :
      let idT : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩ := ⟨⟨𝟙 T'⟩⟩
      let tCurve := h' ≫ bCurve
      let D := MarkedCurveSections.familyOf ((tCurve.app ⟨op T'⟩).toFunctor.obj idT)
      let tests := Over.post (X := T') (yoneda : Scheme.{0} ⥤ SchemePresheaf.{0})
      let d := D.space.hom.hom
      let g := SliceExtension.g ((h'.app ⟨op T'⟩).toFunctor.obj idT)
      let domains := tests ⋙ Over.pullback d ⋙ Over.map (d ≫ yoneda.map g)
      let target := Over.mk (yoneda.map sY)
      let stableMapFiber := tests.op ⋙ yoneda.obj (Over.mk R.toBase)
      let inclusion : stableMapFiber ⟶ domains.op ⋙ yoneda.obj target :=
        Functor.whiskerLeft tests.op (yoneda.map (Over.homMk j hj)) ≫ homRepresentation.hom
      ∀ (V : Over T') (x : stableMapFiber.obj (op V)),
        let f := x.left.app (op V.left) (𝟙 V.left)
        let a := (⟨op V.left⟩ : LocallyDiscrete Scheme.{0}ᵒᵖ)
        let z := (R.equiv (op V.left)).obj ⟨⟨f⟩⟩
        let mapToHom := inclusion.app (op V) x
        let v := V.hom.op.toLoc
        ∃ (k : V.left ⟶ S)
          (u : P.fullsubcategory.obj ⟨op (Over.mk k)⟩)
          (e : (iM.app ⟨op (Over.mk k)⟩).toFunctor.obj u ≅ z.fst)
          (h : ((schemeStack T').toSchPseudofunctor.map v).toFunctor.obj idT = z.snd),
          let s := (⟨op (Over.mk k)⟩ : LocallyDiscrete (Over S)ᵒᵖ)
          let F := u.obj.of.obj
          let forgotten := (p₀.app s).toFunctor.obj u
          let toModel :=
            (tCurve.naturality v).inv.toNatTrans.app idT ≫
              (tCurve.app a).toFunctor.map (eqToHom h) ≫
              (bCurve.app a).toFunctor.map
                (z.iso.inv ≫ (p.app a).toFunctor.map e.inv ≫
                  (ip.hom.as.app s).toNatTrans.app u) ≫
              (ib.hom.as.app s).toNatTrans.app forgotten
          let toScheme := ((mp.hom.as.app s).toNatTrans.app u).hom.iso.hom
          mapToHom.left = (pullbackSymmetry (yoneda.map V.hom) d).hom ≫
            (MarkedCurveSections.familyHom toModel).left.hom ≫ toScheme.1.left.hom ≫
            yoneda.map (F.map ≫ pullback.fst sY k)) :
    ∀ (V : Over T')
      (x : ((Over.post (X := T') (yoneda : Scheme.{0} ⥤ SchemePresheaf.{0})).op ⋙
        yoneda.obj (Over.mk R.toBase)).obj (op V)),
      ∃ (k : V.left ⟶ S)
        (u : P.fullsubcategory.obj ⟨op (Over.mk k)⟩)
        (e : (iM.app ⟨op (Over.mk k)⟩).toFunctor.obj u ≅
          ((R.equiv (op V.left)).obj ⟨⟨x.left.app (op V.left) (𝟙 V.left)⟩⟩).fst)
        (h : ((schemeStack T').toSchPseudofunctor.map V.hom.op.toLoc).toFunctor.obj
          (⟨⟨𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩) =
          ((R.equiv (op V.left)).obj ⟨⟨x.left.app (op V.left) (𝟙 V.left)⟩⟩).snd),
        (homRepresentation.hom.app (op V) (x ≫ Over.homMk j hj)).left =
          liftCurveMap (sY := sY) (S := S) (Y := Y) P p₀ mp iM iB p bCurve ib ip h'
            (⟨⟨𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩)
            V.hom ((R.equiv (op V.left)).obj
              ⟨⟨x.left.app (op V.left) (𝟙 V.left)⟩⟩) h k u e := by
  intro V x
  let idT : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩ := ⟨⟨𝟙 T'⟩⟩
  let tCurve := h' ≫ bCurve
  let D : MarkedCurveFamily T' n := MarkedCurveSections.familyOf ((tCurve.app ⟨op T'⟩).toFunctor.obj idT)
  let tests := Over.post (X := T') (yoneda : Scheme.{0} ⥤ SchemePresheaf.{0})
  let d := D.space.hom.hom
  let g := SliceExtension.g ((h'.app ⟨op T'⟩).toFunctor.obj idT)
  let domains := tests ⋙ Over.pullback d ⋙ Over.map (d ≫ yoneda.map g)
  let target := Over.mk (yoneda.map sY)
  let stableMapFiber := tests.op ⋙ yoneda.obj (Over.mk R.toBase)
  let inclusion : stableMapFiber ⟶ domains.op ⋙ yoneda.obj target :=
    Functor.whiskerLeft tests.op (yoneda.map (Over.homMk j hj)) ≫ homRepresentation.hom
  obtain ⟨k, u, e, h, hform⟩ := hpoint V x
  refine ⟨k, u, e, h, ?_⟩
  have hinc : inclusion.app (op V) x =
      homRepresentation.hom.app (op V) (x ≫ Over.homMk j hj) := rfl
  rw [← hinc]
  rw [hform]
  rw [liftCurveMap_def, testCurveMap_def, smallCurveMap_def,
    fibreCurveComparison_def, liftCurveComparison_def]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  rfl

end HodgeAtoms.Stack
