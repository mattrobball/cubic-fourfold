module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism_public.ofPointedFunctor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism_public.ofPointedPullbackIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism_public.ofPointed_genusZero
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families_public.markedCurveFamilies
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

universe u

namespace HodgeAtoms.Stack





set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the pointed-family comparison with the base change functor on marked
curve families. -/
private theorem ofPointedPullback_natural {T T' : Scheme.{u}} {n : ℕ}
    (a : T' ⟶ T) {F G : PointedPrestableFamily T n} (φ : F ⟶ G) :
    (MarkedCurveFamily.ofPointedFunctor T' n).map (PointedPrestableFamily.pullbackMap a φ) ≫
        (MarkedCurveFamily.ofPointedPullbackIso a G).hom =
      (MarkedCurveFamily.ofPointedPullbackIso a F).hom ≫
        (MarkedCurveFamily.pullbackFunctor a n).map
          ((MarkedCurveFamily.ofPointedFunctor T n).map φ) := by
  apply MarkedCurveFamily.hom_ext
  simp only [MarkedCurveFamily.comp_left_hom]
  change yoneda.map (PointedPrestableFamily.pullbackMap a φ).hom ≫
      (PreservesPullback.iso yoneda G.toBase a).hom =
    (PreservesPullback.iso yoneda F.toBase a).hom ≫
      pullback.map (yoneda.map F.toBase) (yoneda.map a) (yoneda.map G.toBase)
        (yoneda.map a) (yoneda.map φ.hom) (𝟙 _) (𝟙 _)
        (by simp only [Category.comp_id, ← yoneda.map_comp, φ.hom_comp_toBase]) (by simp)
  apply pullback.hom_ext
  · simp only [Category.assoc, PreservesPullback.iso_hom_fst, pullback.map,
      pullback.lift_fst, PreservesPullback.iso_hom_fst_assoc,
      ← yoneda.map_comp, PointedPrestableFamily.pullbackMap_hom]
  · simp only [Category.assoc, PreservesPullback.iso_hom_snd, pullback.map,
      pullback.lift_snd, Category.comp_id, ← yoneda.map_comp,
      PointedPrestableFamily.pullbackMap_hom]

set_option backward.isDefEq.respectTransparency false in
/-- The underlying marked family functor on the stable-map fibre. -/
def forgetfulMorphismApp {S Y : Scheme.{u}} {sY : Y ⟶ S} {n : ℕ}
    (P : (markedMapSlicePseudofunctor sY n).ObjectProperty) [P.IsClosedUnderMapObj]
    (T : LocallyDiscrete (Over S)ᵒᵖ) :
    (P.fullsubcategory.comp (catULift.{u + 1})).obj T ⟶
      ((Functor.toPseudofunctor (Functor.op (Over.forget S))).comp
        (markedCurveFamilies.{u} n)).obj T :=
  (ObjectProperty.lift _
    (ULiftHom.down ⋙ (show P.fullsubcategory.obj T ⥤
        MarkedMapObject sY T.as.unop.hom n from ObjectProperty.ι _) ⋙
      (ObjectProperty.ι _ ⋙ PrestableMap.toCurve ⋙
        MarkedCurveFamily.ofPointedFunctor T.as.unop.left n).core)
    (fun F => MarkedCurveFamily.ofPointed_genusZero F.obj.of.property)).toCatHom

set_option backward.isDefEq.respectTransparency false in
/-- Forget the maps on any pullback-closed full subcategory of the marked-map groupoids. -/
def forgetfulMorphismOn {S Y : Scheme.{u}} {sY : Y ⟶ S} {n : ℕ}
    (P : (markedMapSlicePseudofunctor sY n).ObjectProperty) [P.IsClosedUnderMapObj] :
    (P.fullsubcategory.comp (catULift.{u + 1})).StrongTrans
      ((Functor.toPseudofunctor (Functor.op (Over.forget S))).comp
        (markedCurveFamilies.{u} n)) where
  app := forgetfulMorphismApp P
  naturality {T T'} f := Cat.Hom.isoMk (NatIso.ofComponents
    (fun F => ObjectProperty.isoMk _ (Core.isoMk
      (MarkedCurveFamily.ofPointedPullbackIso f.as.unop.left F.obj.of.obj.curve)))
    (by
      intro F G φ
      apply ObjectProperty.hom_ext
      apply Core.hom_ext
      change (MarkedCurveFamily.ofPointedFunctor _ _).map
          (((markedMapPull sY n f.as.unop).map φ.down.hom).iso.hom.hom.curve) ≫ _ = _
      have hCurve : ((markedMapPull sY n f.as.unop).map φ.down.hom).iso.hom.hom.curve =
          PointedPrestableFamily.pullbackMap f.as.unop.left φ.down.hom.iso.hom.hom.curve := by
        simp only [markedMapPull, Functor.core_map_iso_hom, ObjectProperty.lift_map,
          ObjectProperty.homMk_hom, Functor.comp_map, ObjectProperty.ι_map,
          PrestableMap.pullbackFunctor_map]
        dsimp only [PrestableMap.postcompFunctor]
        rw [PrestableMap.pullbackMap_curve]
      rw [hCurve]
      exact ofPointedPullback_natural f.as.unop.left φ.down.hom.iso.hom.hom.curve))
  naturality_naturality := by
    intro T T' f g η
    have e : f = g := Discrete.ext (Discrete.eq_of_hom η)
    subst g
    have h : η = 𝟙 f := Subsingleton.elim _ _
    subst η
    simp
  naturality_id := by
    intro T
    apply Cat.Hom₂.ext
    ext F
    apply ObjectProperty.hom_ext
    apply Core.hom_ext
    apply MarkedCurveFamily.hom_ext
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.leftUnitor_hom_app, Cat.rightUnitor_inv_app, eqToHom_refl, Category.comp_id,
      Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans, NatIso.ofComponents_hom_app]
    let C := F.obj.of.obj.curve
    let X := MarkedCurveFamily.ofPointed C
    change ((MarkedCurveFamily.ofPointedPullbackIso (𝟙 _) C).hom ≫
        (MarkedCurveFamily.pullbackIdIso _ n).hom.app X).1.left.hom =
      yoneda.map (((markedMapPullId sY n T.as.unop).hom.app F.obj).iso.hom.hom.curve.hom)
    change (PreservesPullback.iso yoneda C.toBase (𝟙 _)).hom ≫
        pullback.fst (yoneda.map C.toBase) (yoneda.map (𝟙 _)) =
      yoneda.map (((markedMapPullId sY n T.as.unop).hom.app F.obj).iso.hom.hom.curve.hom)
    rw [PreservesPullback.iso_hom_fst]
    congr 1
    simp only [markedMapPullId, NatIso.ofComponents_hom_app, Core.isoMk_hom_iso]
    erw [ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom, PrestableMap.isoMk_hom_curve]
    exact (PointedPrestableFamily.pullbackIdIso_hom_hom C).symm
  naturality_comp := by
    intro T T' T'' f g
    apply Cat.Hom₂.ext
    ext F
    apply ObjectProperty.hom_ext
    apply Core.hom_ext
    apply MarkedCurveFamily.hom_ext
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.associator_hom_app, Cat.associator_inv_app]
    simp only [Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans, NatIso.ofComponents_hom_app,
      ObjectProperty.isoMk_hom, eqToHom_refl, Category.comp_id, Category.id_comp]
    let C := F.obj.of.obj.curve
    let X := MarkedCurveFamily.ofPointed C
    let a := f.as.unop.left
    let b := g.as.unop.left
    change ((MarkedCurveFamily.ofPointedPullbackIso (b ≫ a) C).hom ≫
        (MarkedCurveFamily.pullbackCompIso a b n).hom.app X).1.left.hom =
      (((MarkedCurveFamily.ofPointedFunctor _ n).map
          (((markedMapPullComp sY n f.as.unop g.as.unop).hom.app F.obj).iso.hom.hom.curve)) ≫
        (MarkedCurveFamily.ofPointedPullbackIso b (C.pullback a)).hom ≫
        (MarkedCurveFamily.pullbackFunctor b n).map
          (MarkedCurveFamily.ofPointedPullbackIso a C).hom).1.left.hom
    have hCurve : ((markedMapPullComp sY n f.as.unop g.as.unop).hom.app
        F.obj).iso.hom.hom.curve = (C.pullbackCompIso a b).inv := by
      simp only [markedMapPullComp, NatIso.ofComponents_hom_app, Core.isoMk_hom_iso]
      erw [ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom, PrestableMap.isoMk_hom_curve]
      rfl
    rw [hCurve]
    let p := C.toBase
    let yp := yoneda.map p
    let ya := yoneda.map a
    let yb := yoneda.map b
    let yab := yoneda.map (b ≫ a)
    change (PreservesPullback.iso yoneda p (b ≫ a)).hom ≫
        pullback.lift
          (pullback.lift (pullback.fst yp yab) (pullback.snd yp yab ≫ yb)
            (by
              rw [pullback.condition]
              exact (congrArg (pullback.snd yp yab ≫ ·) (yoneda.map_comp b a)).trans
                (Category.assoc _ _ _).symm))
          (pullback.snd yp yab) (pullback.lift_snd _ _ _) =
      yoneda.map (C.pullbackCompIso a b).inv.hom ≫
        (PreservesPullback.iso yoneda (pullback.snd p a) b).hom ≫
        pullback.map (yoneda.map (pullback.snd p a)) yb (pullback.snd yp ya) yb
          (PreservesPullback.iso yoneda p a).hom (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, PreservesPullback.iso_hom_snd]) (by simp)
    rw [PointedPrestableFamily.pullbackCompIso_inv_hom]
    dsimp only [p, yp, ya, yb, yab]
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · simp only [Category.assoc, pullback.map, pullback.lift_fst,
          PreservesPullback.iso_hom_fst_assoc, PreservesPullback.iso_hom_fst,
          ← yoneda.map_comp, pullbackLeftPullbackSndIso_inv_fst]
      · simp only [Category.assoc, pullback.map, pullback.lift_fst,
          pullback.lift_snd, PreservesPullback.iso_hom_snd, PreservesPullback.iso_hom_snd_assoc,
          PreservesPullback.iso_hom_fst_assoc, ← yoneda.map_comp,
          pullbackLeftPullbackSndIso_inv_fst_snd]
    · simp only [Category.assoc, pullback.map, pullback.lift_snd,
        PreservesPullback.iso_hom_snd, Category.comp_id, ← yoneda.map_comp, pullbackLeftPullbackSndIso_inv_snd_snd]


end HodgeAtoms.Stack
