module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.slice_lift
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.def.stack_layer.slice_extension
public import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
public import HodgeAtoms.Nodes.def.stack_layer.slice_extension.fiber_core_public.g
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf_pointOf_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.stable_map_open_aux
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.slice_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback_public.pullbackStackOver
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import Mathlib.CategoryTheory.MorphismProperty.Representable

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Clause (i) of the openness property for one fixed test scheme and one fixed pair of
moduli points, with the lift constructor treated as a black box: if the `liftCurveMap` maps
attached to the two moduli points agree at every curve point of `R'` for which the two slice
lifts admit isomorphisms to the two 2-fibre-product points over `V`, then there is a unique
isomorphism `φ : a₁ ≅ a₂` compatible with `η₁` and `η₂`. -/
theorem stableMapUniversalOpenProperty_clauseOne_of_hlift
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
    (hFaithful : ∀ T : Scheme.{0}, (p.app ⟨op T⟩).toFunctor.Faithful)
    {T' : Scheme.{0}}
    (h' : (schemeStack T').toSchPseudofunctor ⟶ sliceExtension (prestableCurveStack n S))
    (R' : SpaceRep q h')
    (eR : R'.space ≅
      (MarkedCurveSections.familyOf
        (((h' ≫ bCurve).app ⟨op T'⟩).toFunctor.obj
          (⟨⟨𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩))).space.left.obj)
    (heR_base : eR.hom ≫
      (MarkedCurveSections.familyOf
        (((h' ≫ bCurve).app ⟨op T'⟩).toFunctor.obj
          (⟨⟨𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩))).space.hom.hom = R'.toBase)
    (hFamily : ∀ (T : Scheme.{0}) (t : (schemeStack T).toSchPseudofunctor ⟶ sliceExtension (prestableCurveStack n S)),
      let idT : (schemeStack T).toSchPseudofunctor.obj ⟨op T⟩ := ⟨⟨𝟙 T⟩⟩
      let baseFamily := (t.app ⟨op T⟩).toFunctor.obj idT
      let g := SliceExtension.g baseFamily
      let tCurve := t ≫ bCurve
      let D := MarkedCurveSections.familyOf ((tCurve.app ⟨op T⟩).toFunctor.obj idT)
      let tests := Over.post (X := T) (yoneda : Scheme.{0} ⥤ SchemePresheaf.{0})
      let d := D.space.hom.hom
      let domains := tests ⋙ Over.pullback d ⋙ Over.map (d ≫ yoneda.map g)
      let target := Over.mk (yoneda.map sY)
      ∃ (R : SpaceRep p t) (H : Over (yoneda.obj T)) (j : R.space ⟶ H.left),
        IsAlgebraicSpace H.left ∧ (@IsOpenImmersion).presheaf j ∧
        ∃ (hj : j ≫ H.hom = R.toBase)
          (homRepresentation : tests.op ⋙ yoneda.obj H ≅ domains.op ⋙ yoneda.obj target),
          let stableMapFiber := tests.op ⋙ yoneda.obj (Over.mk R.toBase)
          let inclusion : stableMapFiber ⟶ domains.op ⋙ yoneda.obj target :=
            Functor.whiskerLeft tests.op (yoneda.map (Over.homMk j hj)) ≫
              homRepresentation.hom
          ∀ (V : Over T) (x : stableMapFiber.obj (op V)),
            let f := x.left.app (op V.left) (𝟙 V.left)
            let a := (⟨op V.left⟩ : LocallyDiscrete Scheme.{0}ᵒᵖ)
            let z := (R.equiv (op V.left)).obj ⟨⟨f⟩⟩
            let mapToHom := inclusion.app (op V) x
            let v := V.hom.op.toLoc
            ∃ (k : V.left ⟶ S)
              (u : P.fullsubcategory.obj ⟨op (Over.mk k)⟩)
              (e : (iM.app ⟨op (Over.mk k)⟩).toFunctor.obj u ≅ z.fst)
              (h : ((schemeStack T).toSchPseudofunctor.map v).toFunctor.obj idT = z.snd),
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
                yoneda.map (F.map ≫ pullback.fst sY k))
    (V : Scheme.{0}) (v : V ⟶ T')
      (a₁ a₂ : (sliceExtension P.fullsubcategory).obj ⟨op V⟩)
      (η₁ : (p.app ⟨op V⟩).toFunctor.obj a₁ ≅
        (h'.app ⟨op V⟩).toFunctor.obj (⟨⟨v⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op V⟩))
      (η₂ : (p.app ⟨op V⟩).toFunctor.obj a₂ ≅
        (h'.app ⟨op V⟩).toFunctor.obj (⟨⟨v⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op V⟩))
    (hlift : ∀ (zM₁ : CategoricalPullback (p.app ⟨op V⟩).toFunctor (h'.app ⟨op V⟩).toFunctor)
      (hM_snd₁ : ((schemeStack T').toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
        (⟨⟨𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩) = zM₁.snd)
      (kV₁ : V ⟶ S)
      (uV₁ : P.fullsubcategory.obj ⟨op (Over.mk kV₁)⟩)
      (eV₁ : (iM.app ⟨op (Over.mk kV₁)⟩).toFunctor.obj uV₁ ≅ zM₁.fst)
      (_ezM₁ : zM₁ ≅ ({ fst := a₁, snd := ⟨⟨v⟩⟩, iso := η₁ } :
        CategoricalPullback (p.app ⟨op V⟩).toFunctor (h'.app ⟨op V⟩).toFunctor))
      (zM₂ : CategoricalPullback (p.app ⟨op V⟩).toFunctor (h'.app ⟨op V⟩).toFunctor)
      (hM_snd₂ : ((schemeStack T').toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
        (⟨⟨𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩) = zM₂.snd)
      (kV₂ : V ⟶ S)
      (uV₂ : P.fullsubcategory.obj ⟨op (Over.mk kV₂)⟩)
      (eV₂ : (iM.app ⟨op (Over.mk kV₂)⟩).toFunctor.obj uV₂ ≅ zM₂.fst)
      (_ezM₂ : zM₂ ≅ ({ fst := a₂, snd := ⟨⟨v⟩⟩, iso := η₂ } :
        CategoricalPullback (p.app ⟨op V⟩).toFunctor (h'.app ⟨op V⟩).toFunctor))
      (W : Scheme.{0}) (w : W ⟶ V) (z : R'.space.obj (op W))
      (pt_D : (Limits.pullback (yoneda.map v)
        (MarkedCurveSections.familyOf
          (((h' ≫ bCurve).app ⟨op T'⟩).toFunctor.obj
            (⟨⟨𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩))).space.hom.hom).obj (op W))
      (_hpt_fst : (Limits.pullback.fst (yoneda.map v)
        (MarkedCurveSections.familyOf
          (((h' ≫ bCurve).app ⟨op T'⟩).toFunctor.obj
            (⟨⟨𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩))).space.hom.hom).app (op W) pt_D = w)
      (_hpt_snd : (Limits.pullback.snd (yoneda.map v)
        (MarkedCurveSections.familyOf
          (((h' ≫ bCurve).app ⟨op T'⟩).toFunctor.obj
            (⟨⟨𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩))).space.hom.hom).app (op W) pt_D =
        eR.hom.app (op W) z),
      (liftCurveMap (sY := sY) (S := S) (Y := Y) P p₀ mp iM iB p bCurve ib ip h'
        (⟨⟨𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩)
        v zM₁ hM_snd₁ kV₁ uV₁ eV₁).app (op W) pt_D =
      (liftCurveMap (sY := sY) (S := S) (Y := Y) P p₀ mp iM iB p bCurve ib ip h'
        (⟨⟨𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩)
        v zM₂ hM_snd₂ kV₂ uV₂ eV₂).app (op W) pt_D) :
    ∃! φ : a₁ ≅ a₂, ((p.app ⟨op V⟩).toFunctor.mapIso φ).hom ≫ η₂.hom = η₁.hom := by
  classical
  obtain ⟨R, H, j, hHalg, hOpenJ, hj, homRepresentation, hpoint⟩ := hFamily T' h'
  let ptv : (schemeStack T').toSchPseudofunctor.obj ⟨op V⟩ := ⟨⟨v⟩⟩
  let c₁ : CategoricalPullback (p.app ⟨op V⟩).toFunctor (h'.app ⟨op V⟩).toFunctor :=
    { fst := a₁, snd := ptv, iso := η₁ }
  let c₂ : CategoricalPullback (p.app ⟨op V⟩).toFunctor (h'.app ⟨op V⟩).toFunctor :=
    { fst := a₂, snd := ptv, iso := η₂ }
  let f₁ : R.space.obj (op V) := R.pointOf c₁
  let f₂ : R.space.obj (op V) := R.pointOf c₂
  have hbase₁ : R.toBase.app (op V) f₁ = v := by
    have h := SpaceRep.toBase_pointOf R c₁
    have hc : c₁.snd = schemePt v := by
      change ULift.up (Discrete.mk v) = schemePt v
      exact (schemePt_eq_mk v).symm
    rw [hc, objEquiv_schemePt] at h
    exact h
  have hbase₂ : R.toBase.app (op V) f₂ = v := by
    have h := SpaceRep.toBase_pointOf R c₂
    have hc : c₂.snd = schemePt v := by
      change ULift.up (Discrete.mk v) = schemePt v
      exact (schemePt_eq_mk v).symm
    rw [hc, objEquiv_schemePt] at h
    exact h
  have hmap₁ : yonedaEquiv.symm f₁ ≫ R.toBase = yoneda.map v := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply, yonedaEquiv_yoneda_map]
    exact hbase₁
  have hmap₂ : yonedaEquiv.symm f₂ ≫ R.toBase = yoneda.map v := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply, yonedaEquiv_yoneda_map]
    exact hbase₂
  let Vover : Over T' := Over.mk v
  let x₁ : (Over.post (X := T') (yoneda : Scheme.{0} ⥤ SchemePresheaf.{0})).obj Vover ⟶
      Over.mk R.toBase := Over.homMk (yonedaEquiv.symm f₁) hmap₁
  let x₂ : (Over.post (X := T') (yoneda : Scheme.{0} ⥤ SchemePresheaf.{0})).obj Vover ⟶
      Over.mk R.toBase := Over.homMk (yonedaEquiv.symm f₂) hmap₂
  have hx₁ : yonedaEquiv x₁.left = f₁ := yonedaEquiv.apply_symm_apply f₁
  have hx₂ : yonedaEquiv x₂.left = f₂ := yonedaEquiv.apply_symm_apply f₂
  have hx₁eval : x₁.left.app (op Vover.left) (𝟙 Vover.left) = f₁ := by
    change yonedaEquiv x₁.left = f₁
    exact hx₁
  have hx₂eval : x₂.left.app (op Vover.left) (𝟙 Vover.left) = f₂ := by
    change yonedaEquiv x₂.left = f₂
    exact hx₂
  let z₁ : CategoricalPullback (p.app ⟨op V⟩).toFunctor (h'.app ⟨op V⟩).toFunctor :=
    R.objOf (x₁.left.app (op Vover.left) (𝟙 Vover.left))
  let z₂ : CategoricalPullback (p.app ⟨op V⟩).toFunctor (h'.app ⟨op V⟩).toFunctor :=
    R.objOf (x₂.left.app (op Vover.left) (𝟙 Vover.left))
  have hz₁eq : z₁ = R.objOf f₁ := by
    change R.objOf (x₁.left.app (op Vover.left) (𝟙 Vover.left)) = R.objOf f₁
    rw [hx₁eval]
  have hz₂eq : z₂ = R.objOf f₂ := by
    change R.objOf (x₂.left.app (op Vover.left) (𝟙 Vover.left)) = R.objOf f₂
    rw [hx₂eval]
  let ez₁ : z₁ ≅ c₁ := eqToIso hz₁eq ≪≫
    Classical.choice (R.objOf_pointOf_iso c₁)
  let ez₂ : z₂ ≅ c₂ := eqToIso hz₂eq ≪≫
    Classical.choice (R.objOf_pointOf_iso c₂)
  let idT' : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩ := ⟨⟨𝟙 T'⟩⟩
  let Dcurve : MarkedCurveFamily T' n := MarkedCurveSections.familyOf
    (((h' ≫ bCurve).app ⟨op T'⟩).toFunctor.obj idT')
  let d := Dcurve.space.hom.hom
  -- the two points of the representing space have slice lifts with the same curve maps
  have hj₁ := hpoint Vover x₁
  have hj₂ := hpoint Vover x₂
  -- extract the slice lifts and compatibility equations
  obtain ⟨k₁, u₁, e₁, h₁, hform₁⟩ := hj₁
  obtain ⟨k₂, u₂, e₂, h₂, hform₂⟩ := hj₂
  have hle : @IsOpenImmersion ≤ MorphismProperty.monomorphisms AlgebraicGeometry.Scheme :=
    fun _ _ f hf => (inferInstance : Mono f)
  have hmono : Mono j :=
    MorphismProperty.presheaf_monomorphisms_le_monomorphisms _
      (MorphismProperty.relative_monotone (F := yoneda) hle j hOpenJ)
  -- the raw hpoint formula is the value of the liftCurveMap map
  have hconv₁ :
      ((Functor.whiskerLeft (Over.post (X := T') (yoneda : Scheme.{0} ⥤ SchemePresheaf.{0})).op
        (yoneda.map (Over.homMk j hj)) ≫ homRepresentation.hom).app (op Vover) x₁).left =
        liftCurveMap (sY := sY) (S := S) (Y := Y) P p₀ mp iM iB p bCurve ib ip h' idT'
          v z₁ h₁ k₁ u₁ e₁ := by
    rw [hform₁]
    rw [liftCurveMap_def, testCurveMap_def, smallCurveMap_def,
      fibreCurveComparison_def, liftCurveComparison_def]
    simp only [Vover, idT', z₁, CategoryTheory.Functor.map_comp, Category.assoc]
    rfl
  have hconv₂ :
      ((Functor.whiskerLeft (Over.post (X := T') (yoneda : Scheme.{0} ⥤ SchemePresheaf.{0})).op
        (yoneda.map (Over.homMk j hj)) ≫ homRepresentation.hom).app (op Vover) x₂).left =
        liftCurveMap (sY := sY) (S := S) (Y := Y) P p₀ mp iM iB p bCurve ib ip h' idT'
          v z₂ h₂ k₂ u₂ e₂ := by
    rw [hform₂]
    rw [liftCurveMap_def, testCurveMap_def, smallCurveMap_def,
      fibreCurveComparison_def, liftCurveComparison_def]
    simp only [Vover, idT', z₂, CategoryTheory.Functor.map_comp, Category.assoc]
    rfl
  have hinc₁ :
      ((Functor.whiskerLeft (Over.post (X := T') (yoneda : Scheme.{0} ⥤ SchemePresheaf.{0})).op
        (yoneda.map (Over.homMk j hj)) ≫ homRepresentation.hom).app (op Vover) x₁) =
        homRepresentation.hom.app (op Vover) (x₁ ≫ Over.homMk j hj) := rfl
  have hinc₂ :
      ((Functor.whiskerLeft (Over.post (X := T') (yoneda : Scheme.{0} ⥤ SchemePresheaf.{0})).op
        (yoneda.map (Over.homMk j hj)) ≫ homRepresentation.hom).app (op Vover) x₂) =
        homRepresentation.hom.app (op Vover) (x₂ ≫ Over.homMk j hj) := rfl
  have hconv₁' :
      (homRepresentation.hom.app (op Vover) (x₁ ≫ Over.homMk j hj)).left =
        liftCurveMap (sY := sY) (S := S) (Y := Y) P p₀ mp iM iB p bCurve ib ip h' idT'
          v z₁ h₁ k₁ u₁ e₁ := by
    rw [← hinc₁]
    exact hconv₁
  have hconv₂' :
      (homRepresentation.hom.app (op Vover) (x₂ ≫ Over.homMk j hj)).left =
        liftCurveMap (sY := sY) (S := S) (Y := Y) P p₀ mp iM iB p bCurve ib ip h' idT'
          v z₂ h₂ k₂ u₂ e₂ := by
    rw [← hinc₂]
    exact hconv₂
  have hlift_eq :
      liftCurveMap (sY := sY) (S := S) (Y := Y) P p₀ mp iM iB p bCurve ib ip h' idT'
          v z₁ h₁ k₁ u₁ e₁ =
        liftCurveMap (sY := sY) (S := S) (Y := Y) P p₀ mp iM iB p bCurve ib ip h' idT'
          v z₂ h₂ k₂ u₂ e₂ := by
    apply presheaf_ext_yoneda
    intro W pt
    let w : W ⟶ V := (Limits.pullback.fst (yoneda.map v) d).app (op W) pt
    let s : Dcurve.space.left.obj.obj (op W) :=
      (Limits.pullback.snd (yoneda.map v) d).app (op W) pt
    let z : R'.space.obj (op W) := eR.inv.app (op W) s
    have h_s_eq : eR.hom.app (op W) z = s := by
      change eR.hom.app (op W) (eR.inv.app (op W) s) = s
      exact congrArg (fun η => η.app (op W) s) eR.inv_hom_id
    have hwv : w ≫ v = d.app (op W) s := by
      have hcond := congrArg (fun η => η.app (op W) pt)
        (Limits.pullback.condition (f := yoneda.map v) (g := d))
      have hleft : ((Limits.pullback.fst (yoneda.map v) d ≫ yoneda.map v).app (op W)) pt =
          w ≫ v := by
        simp [w]
      have hright : ((Limits.pullback.snd (yoneda.map v) d ≫ d).app (op W)) pt =
          d.app (op W) s := rfl
      exact hleft.symm.trans (hcond.trans hright)
    have hRbase : R'.toBase.app (op W) z = w ≫ v := by
      have h := congrArg (fun η => η.app (op W) z) heR_base
      change d.app (op W) (eR.hom.app (op W) z) = R'.toBase.app (op W) z at h
      rw [h_s_eq, ← hwv] at h
      exact h.symm
    have hz : ((R'.equiv (op W)).obj (ULift.up (Discrete.mk z))).snd =
        (ULift.up (Discrete.mk (w ≫ v)) :
          (schemeStack T').toSchPseudofunctor.obj ⟨op W⟩) := by
      have h := SpaceRep.objOf_snd R' z
      rw [hRbase] at h
      rw [schemePt_eq_mk] at h
      exact h
    have hpt_fst : (Limits.pullback.fst (yoneda.map v) d).app (op W) pt = w := rfl
    have hpt_snd : (Limits.pullback.snd (yoneda.map v) d).app (op W) pt = eR.hom.app (op W) z := by
      change s = eR.hom.app (op W) z
      exact h_s_eq.symm
    have hpt := hlift z₁ h₁ k₁ u₁ e₁ ez₁ z₂ h₂ k₂ u₂ e₂ ez₂
      W w z pt hpt_fst hpt_snd
    exact hpt
  have hhomrep_eq :
      homRepresentation.hom.app (op Vover) (x₁ ≫ Over.homMk j hj) =
        homRepresentation.hom.app (op Vover) (x₂ ≫ Over.homMk j hj) := by
    apply Over.OverMorphism.ext
    rw [hconv₁', hconv₂']
    exact hlift_eq
  have hinj : Function.Injective (homRepresentation.hom.app (op Vover)) := by
    intro a b hab
    have h1 : homRepresentation.inv.app (op Vover)
        (homRepresentation.hom.app (op Vover) a) = a :=
      Iso.hom_inv_id_apply (homRepresentation.app (op Vover)) a
    have h2 : homRepresentation.inv.app (op Vover)
        (homRepresentation.hom.app (op Vover) b) = b :=
      Iso.hom_inv_id_apply (homRepresentation.app (op Vover)) b
    exact h1.symm.trans ((congrArg (fun x => homRepresentation.inv.app (op Vover) x) hab).trans h2)
  have hxeq : x₁ ≫ Over.homMk j hj = x₂ ≫ Over.homMk j hj :=
    hinj hhomrep_eq
  have hleft_eq : x₁.left ≫ j = x₂.left ≫ j := by
    simpa using congrArg Over.Hom.left hxeq
  have hxleft : x₁.left = x₂.left := (cancel_mono j).1 hleft_eq
  have heval : x₁.left.app (op Vover.left) (𝟙 Vover.left) =
      x₂.left.app (op Vover.left) (𝟙 Vover.left) := by
    rw [hxleft]
  have hf : f₁ = f₂ := hx₁eval.symm.trans (heval.trans hx₂eval)
  have hz : z₁ = z₂ := by
    rw [hz₁eq, hz₂eq, hf]
  let e : c₁ ≅ c₂ := ez₁.symm ≪≫ eqToIso hz ≪≫ ez₂
  let φ : a₁ ≅ a₂ := asIso e.hom.fst
  have hsnd_id : e.hom.snd = 𝟙 ptv :=
    schemeStack_hom_subsingleton ⟨op V⟩ c₁.snd c₂.snd e.hom.snd (𝟙 c₂.snd)
  have hφcompat : ((p.app ⟨op V⟩).toFunctor.mapIso φ).hom ≫ η₂.hom = η₁.hom := by
    have hw := e.hom.w
    change (p.app ⟨op V⟩).toFunctor.map e.hom.fst ≫ η₂.hom =
      η₁.hom ≫ (h'.app ⟨op V⟩).toFunctor.map e.hom.snd at hw
    rw [hsnd_id, CategoryTheory.Functor.map_id, Category.comp_id] at hw
    exact hw
  refine ⟨φ, hφcompat, ?_⟩
  intro ψ hψ
  have hpmap : (p.app ⟨op V⟩).toFunctor.map ψ.hom =
      (p.app ⟨op V⟩).toFunctor.map φ.hom := by
    apply (cancel_mono η₂.hom).1
    exact hψ.trans hφcompat.symm
  exact Iso.ext ((hFaithful V).map_injective hpmap)

set_option backward.isDefEq.respectTransparency false in
/-- Clause (i) of the openness property in abstract form: if the `liftCurveMap` maps attached
to two moduli points over a test scheme agree at every curve point of `R'`, then the two moduli
points are isomorphic by a unique isomorphism compatible with the identifications to the base
family. The hypothesis is assumed only for curve points whose slice lifts admit isomorphisms to
the two 2-fibre-product points over `V`. -/
theorem stableMapUniversalOpenProperty_clauseOne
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
    (hFaithful : ∀ T : Scheme.{0}, (p.app ⟨op T⟩).toFunctor.Faithful)
    {T' : Scheme.{0}}
    (h' : (schemeStack T').toSchPseudofunctor ⟶ sliceExtension (prestableCurveStack n S))
    (R' : SpaceRep q h')
    (eR : R'.space ≅
      (MarkedCurveSections.familyOf
        (((h' ≫ bCurve).app ⟨op T'⟩).toFunctor.obj
          (⟨⟨𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩))).space.left.obj)
    (heR_base : eR.hom ≫
      (MarkedCurveSections.familyOf
        (((h' ≫ bCurve).app ⟨op T'⟩).toFunctor.obj
          (⟨⟨𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩))).space.hom.hom = R'.toBase)
    (hFamily : ∀ (T : Scheme.{0}) (t : (schemeStack T).toSchPseudofunctor ⟶ sliceExtension (prestableCurveStack n S)),
      let idT : (schemeStack T).toSchPseudofunctor.obj ⟨op T⟩ := ⟨⟨𝟙 T⟩⟩
      let baseFamily := (t.app ⟨op T⟩).toFunctor.obj idT
      let g := SliceExtension.g baseFamily
      let tCurve := t ≫ bCurve
      let D := MarkedCurveSections.familyOf ((tCurve.app ⟨op T⟩).toFunctor.obj idT)
      let tests := Over.post (X := T) (yoneda : Scheme.{0} ⥤ SchemePresheaf.{0})
      let d := D.space.hom.hom
      let domains := tests ⋙ Over.pullback d ⋙ Over.map (d ≫ yoneda.map g)
      let target := Over.mk (yoneda.map sY)
      ∃ (R : SpaceRep p t) (H : Over (yoneda.obj T)) (j : R.space ⟶ H.left),
        IsAlgebraicSpace H.left ∧ (@IsOpenImmersion).presheaf j ∧
        ∃ (hj : j ≫ H.hom = R.toBase)
          (homRepresentation : tests.op ⋙ yoneda.obj H ≅ domains.op ⋙ yoneda.obj target),
          let stableMapFiber := tests.op ⋙ yoneda.obj (Over.mk R.toBase)
          let inclusion : stableMapFiber ⟶ domains.op ⋙ yoneda.obj target :=
            Functor.whiskerLeft tests.op (yoneda.map (Over.homMk j hj)) ≫
              homRepresentation.hom
          ∀ (V : Over T) (x : stableMapFiber.obj (op V)),
            let f := x.left.app (op V.left) (𝟙 V.left)
            let a := (⟨op V.left⟩ : LocallyDiscrete Scheme.{0}ᵒᵖ)
            let z := (R.equiv (op V.left)).obj ⟨⟨f⟩⟩
            let mapToHom := inclusion.app (op V) x
            let v := V.hom.op.toLoc
            ∃ (k : V.left ⟶ S)
              (u : P.fullsubcategory.obj ⟨op (Over.mk k)⟩)
              (e : (iM.app ⟨op (Over.mk k)⟩).toFunctor.obj u ≅ z.fst)
              (h : ((schemeStack T).toSchPseudofunctor.map v).toFunctor.obj idT = z.snd),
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
                yoneda.map (F.map ≫ pullback.fst sY k))
    (hEqLift : ∀ (V : Scheme.{0}) (v : V ⟶ T')
      (a₁ a₂ : (sliceExtension P.fullsubcategory).obj ⟨op V⟩)
      (η₁ : (p.app ⟨op V⟩).toFunctor.obj a₁ ≅
        (h'.app ⟨op V⟩).toFunctor.obj (⟨⟨v⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op V⟩))
      (η₂ : (p.app ⟨op V⟩).toFunctor.obj a₂ ≅
        (h'.app ⟨op V⟩).toFunctor.obj (⟨⟨v⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op V⟩))
      (zM₁ : CategoricalPullback (p.app ⟨op V⟩).toFunctor (h'.app ⟨op V⟩).toFunctor)
      (hM_snd₁ : ((schemeStack T').toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
        (⟨⟨𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩) = zM₁.snd)
      (kV₁ : V ⟶ S)
      (uV₁ : P.fullsubcategory.obj ⟨op (Over.mk kV₁)⟩)
      (eV₁ : (iM.app ⟨op (Over.mk kV₁)⟩).toFunctor.obj uV₁ ≅ zM₁.fst)
      (_ezM₁ : zM₁ ≅ ({ fst := a₁, snd := ⟨⟨v⟩⟩, iso := η₁ } :
        CategoricalPullback (p.app ⟨op V⟩).toFunctor (h'.app ⟨op V⟩).toFunctor))
      (zM₂ : CategoricalPullback (p.app ⟨op V⟩).toFunctor (h'.app ⟨op V⟩).toFunctor)
      (hM_snd₂ : ((schemeStack T').toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
        (⟨⟨𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩) = zM₂.snd)
      (kV₂ : V ⟶ S)
      (uV₂ : P.fullsubcategory.obj ⟨op (Over.mk kV₂)⟩)
      (eV₂ : (iM.app ⟨op (Over.mk kV₂)⟩).toFunctor.obj uV₂ ≅ zM₂.fst)
      (_ezM₂ : zM₂ ≅ ({ fst := a₂, snd := ⟨⟨v⟩⟩, iso := η₂ } :
        CategoricalPullback (p.app ⟨op V⟩).toFunctor (h'.app ⟨op V⟩).toFunctor))
      (W : Scheme.{0}) (w : W ⟶ V) (z : R'.space.obj (op W))
      (pt_D : (Limits.pullback (yoneda.map v)
        (MarkedCurveSections.familyOf
          (((h' ≫ bCurve).app ⟨op T'⟩).toFunctor.obj
            (⟨⟨𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩))).space.hom.hom).obj (op W))
      (_hpt_fst : (Limits.pullback.fst (yoneda.map v)
        (MarkedCurveSections.familyOf
          (((h' ≫ bCurve).app ⟨op T'⟩).toFunctor.obj
            (⟨⟨𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩))).space.hom.hom).app (op W) pt_D = w)
      (_hpt_snd : (Limits.pullback.snd (yoneda.map v)
        (MarkedCurveSections.familyOf
          (((h' ≫ bCurve).app ⟨op T'⟩).toFunctor.obj
            (⟨⟨𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩))).space.hom.hom).app (op W) pt_D =
        eR.hom.app (op W) z),
      (liftCurveMap (sY := sY) (S := S) (Y := Y) P p₀ mp iM iB p bCurve ib ip h'
        (⟨⟨𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩)
        v zM₁ hM_snd₁ kV₁ uV₁ eV₁).app (op W) pt_D =
      (liftCurveMap (sY := sY) (S := S) (Y := Y) P p₀ mp iM iB p bCurve ib ip h'
        (⟨⟨𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩)
        v zM₂ hM_snd₂ kV₂ uV₂ eV₂).app (op W) pt_D) :
    ∀ (V : Scheme.{0}) (v : V ⟶ T')
      (a₁ a₂ : (sliceExtension P.fullsubcategory).obj ⟨op V⟩)
      (η₁ : (p.app ⟨op V⟩).toFunctor.obj a₁ ≅
        (h'.app ⟨op V⟩).toFunctor.obj (⟨⟨v⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op V⟩))
      (η₂ : (p.app ⟨op V⟩).toFunctor.obj a₂ ≅
        (h'.app ⟨op V⟩).toFunctor.obj (⟨⟨v⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op V⟩)),
      ∃! φ : a₁ ≅ a₂, ((p.app ⟨op V⟩).toFunctor.mapIso φ).hom ≫ η₂.hom = η₁.hom := by
  intro V v a₁ a₂ η₁ η₂
  exact stableMapUniversalOpenProperty_clauseOne_of_hlift sY P p₀ mp iM iB p q bCurve ib ip
    hFaithful h' R' eR heR_base hFamily V v a₁ a₂ η₁ η₂
    (fun zM₁ hM_snd₁ kV₁ uV₁ eV₁ ezM₁ zM₂ hM_snd₂ kV₂ uV₂ eV₂ ezM₂
      W w z pt_D hpt_fst hpt_snd =>
      hEqLift V v a₁ a₂ η₁ η₂ zM₁ hM_snd₁ kV₁ uV₁ eV₁ ezM₁
        zM₂ hM_snd₂ kV₂ uV₂ eV₂ ezM₂ W w z pt_D hpt_fst hpt_snd)

end HodgeAtoms.Stack
