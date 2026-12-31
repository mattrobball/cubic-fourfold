module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.slice_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.slice_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.slice_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.retraction
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf_pointOf_iso

public section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

/-- The restriction of the identity point of a scheme along `a` is the point `a`. -/
private theorem schemePt_id_restrict {T W : Scheme.{0}} (a : W ⟶ T) :
    ((schemeStack T).toSchPseudofunctor.map a.op.toLoc).toFunctor.obj
      (⟨⟨𝟙 T⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨op T⟩) = schemePt (d := op W) a := by
  have hidT : (⟨⟨𝟙 T⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨op T⟩) = schemePt (𝟙 T) :=
    (schemePt_eq_mk (𝟙 T)).symm
  rw [hidT]
  exact (schemePt_map a.op (𝟙 T)).trans (congrArg schemePt (Category.comp_id a))

variable {S : Scheme.{0}} {n : ℕ}
  (iB : prestableCurveStack n S ⟶
    (Over.forget S).op.toPseudofunctor.comp (sliceExtension (prestableCurveStack n S)))
  (hB : IsSliceInclusion.{1, 0, 0, 1} (prestableCurveStack n S) iB)
  (bCurve : sliceExtension (prestableCurveStack n S) ⟶ markedCurveStack n)
  (ib : iB ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft bCurve ≅ 𝟙 (prestableCurveStack n S))
  {Y : Scheme.{0}} {sY : Y ⟶ S}
  (P : (markedMapSlicePseudofunctor sY n).ObjectProperty) [P.IsClosedUnderMapObj]
  (p₀ : P.fullsubcategory ⟶ prestableCurveStack n S)
  (mp : liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n S ≅ forgetfulMorphismOn P)
  (iM : P.fullsubcategory ⟶
    (Over.forget S).op.toPseudofunctor.comp (sliceExtension P.fullsubcategory))
  (p : sliceExtension P.fullsubcategory ⟶ sliceExtension (prestableCurveStack n S))
  (ip : iM ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft p ≅ p₀ ≫ iB)
  {T : Scheme.{0}}
  (t : (schemeStack T).toSchPseudofunctor ⟶ sliceExtension (prestableCurveStack n S))

/-- The map of a lift does not change when the object of the 2-fibre product is replaced by an
isomorphic one. -/
theorem liftCurveMap_congr_iso (x₀ : (schemeStack T).toSchPseudofunctor.obj ⟨op T⟩)
    {W : Scheme.{0}} (a : W ⟶ T)
    (z z' : CategoricalPullback (p.app ⟨op W⟩).toFunctor (t.app ⟨op W⟩).toFunctor)
    (h : ((schemeStack T).toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x₀ = z.snd)
    (h' : ((schemeStack T).toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x₀ = z'.snd)
    (l : z ≅ z') (k : W ⟶ S) (u : P.fullsubcategory.obj ⟨op (Over.mk k)⟩)
    (e : (iM.app ⟨op (Over.mk k)⟩).toFunctor.obj u ≅ z.fst) :
    liftCurveMap P p₀ mp iM iB p bCurve ib ip t x₀ a z' h' k u
        (e ≪≫ (CategoricalPullback.π₁ _ _).mapIso l) =
      liftCurveMap P p₀ mp iM iB p bCurve ib ip t x₀ a z h k u e := by
  rw [liftCurveMap_def, liftCurveMap_def, fibreCurveComparison_def, fibreCurveComparison_def]
  exact congrArg (testCurveMap P p₀ mp _ (s := ⟨op (Over.mk k)⟩) a u)
    (comparison_congr_iso (t.app ⟨op W⟩).toFunctor (p.app ⟨op W⟩).toFunctor
      (bCurve.app ⟨op W⟩).toFunctor (fun _ _ => ⟨fun m n => hom_schemeFibre_eq m n⟩) h h'
      z.iso z'.iso ((CategoricalPullback.π₁ _ _).mapIso l) l.hom.snd l.hom.w e _ _)

include hB in
/-- A point of the space representing the 2-fibre product is determined by the map to `Y` of a lift
of the object attached to it. -/
theorem spaceRep_point_ext (R : SpaceRep p t) (V : Over T)
    (x x' : (Over.post (X := T) (yoneda : Scheme.{0} ⥤ _)).obj V ⟶ Over.mk R.toBase)
    (k : V.left ⟶ S) (u u' : P.fullsubcategory.obj ⟨op (Over.mk k)⟩)
    (e : (iM.app ⟨op (Over.mk k)⟩).toFunctor.obj u ≅
      ((R.equiv (op V.left)).obj ⟨⟨yonedaEquiv x.left⟩⟩).fst)
    (e' : (iM.app ⟨op (Over.mk k)⟩).toFunctor.obj u' ≅
      ((R.equiv (op V.left)).obj ⟨⟨yonedaEquiv x'.left⟩⟩).fst)
    (heq : liftCurveMap P p₀ mp iM iB p bCurve ib ip t ⟨⟨𝟙 T⟩⟩ V.hom _ (spaceRep_test_snd R V x)
        k u e =
      liftCurveMap P p₀ mp iM iB p bCurve ib ip t ⟨⟨𝟙 T⟩⟩ V.hom _ (spaceRep_test_snd R V x')
        k u' e') : x = x' := by
  obtain ⟨m⟩ := nonempty_hom_of_liftCurveMap_eq iB hB bCurve ib P p₀ mp iM p ip t ⟨⟨𝟙 T⟩⟩ V.hom
    _ _ (spaceRep_test_snd R V x) (spaceRep_test_snd R V x') k u u' e e' heq
  have hfull : (R.equiv (op V.left)).Full := (R.isEquivalence (op V.left)).full
  have m' := (R.equiv (op V.left)).preimage m
  have h1 : yonedaEquiv x.left = yonedaEquiv x'.left := Discrete.eq_of_hom m'
  exact Over.OverMorphism.ext (yonedaEquiv.injective h1)

include hB in
/-- Every map to `Y` attached to a morphism from the restricted family of `t` to the family of a
marked map with the property `P` is the map of a point of the space representing the 2-fibre
product. -/
theorem exists_spaceRep_point (R : SpaceRep p t) (V : Over T)
    (hG : IsGroupoid ((sliceExtension (prestableCurveStack n S)).obj ⟨op V.left⟩))
    (k : V.left ⟶ S) (hk : V.hom ≫ SliceExtension.g ((t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩) = k)
    (u : P.fullsubcategory.obj ⟨op (Over.mk k)⟩)
    (m : ((markedCurveStack.{0} n).map V.hom.op.toLoc).toFunctor.obj
        (((t ≫ bCurve).app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩) ⟶
      (p₀.app ⟨op (Over.mk k)⟩).toFunctor.obj u) :
    ∃ (x : (Over.post (X := T) (yoneda : Scheme.{0} ⥤ _)).obj V ⟶ Over.mk R.toBase)
      (e : (iM.app ⟨op (Over.mk k)⟩).toFunctor.obj u ≅
        ((R.equiv (op V.left)).obj ⟨⟨yonedaEquiv x.left⟩⟩).fst),
      liftCurveMap P p₀ mp iM iB p bCurve ib ip t ⟨⟨𝟙 T⟩⟩ V.hom _ (spaceRep_test_snd R V x) k u e =
        testCurveMap P p₀ mp (((t ≫ bCurve).app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩)
          (s := ⟨op (Over.mk k)⟩) V.hom u m := by
  obtain ⟨z, h, e, hz⟩ := exists_liftCurveMap_eq iB hB bCurve ib P p₀ mp iM p ip t ⟨⟨𝟙 T⟩⟩ V.hom
    hG k hk u m
  have hr : R.toBase.app (op V.left) (R.pointOf z) = V.hom := by
    rw [R.toBase_pointOf, ← h, schemePt_id_restrict]
    exact objEquiv_schemePt (d := op V.left) V.hom
  have hw : yonedaEquiv.symm (R.pointOf z) ≫ R.toBase = yoneda.map V.hom := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply, hr, yonedaEquiv_yoneda_map]
  let x : (Over.post (X := T) (yoneda : Scheme.{0} ⥤ _)).obj V ⟶ Over.mk R.toBase :=
    Over.homMk (yonedaEquiv.symm (R.pointOf z)) hw
  have hx : yonedaEquiv x.left = R.pointOf z := yonedaEquiv.apply_symm_apply _
  obtain ⟨l⟩ := R.objOf_pointOf_iso z
  let l' : z ≅ (R.equiv (op V.left)).obj ⟨⟨yonedaEquiv x.left⟩⟩ :=
    l.symm ≪≫ eqToIso (congrArg (fun r => R.objOf r) hx.symm)
  exact ⟨x, _, (liftCurveMap_congr_iso iB bCurve ib P p₀ mp iM p ip t ⟨⟨𝟙 T⟩⟩ V.hom z _ h
    (spaceRep_test_snd R V x) l' k u e).trans hz⟩

end HodgeAtoms.Stack
