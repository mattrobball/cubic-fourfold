module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.comparison_data.target_map_from_points
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.curve_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.tautological_curve_public.tautologicalCurve
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_target_morphism_public.universalTargetMorphism

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

/-- If an object of the 2-fibre product is isomorphic to the `eAbs`-image of a slice-extension
object `z`, then the point of a target morphism `F` satisfying the absolute-target comparison
condition at that object is the slice-extension target point of `z`. -/
theorem onComparison_point_eq_of_iso
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (iU : (tautologicalCurve Y n β).1 ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension (tautologicalCurve Y n β).1))
    (eAbs : sliceExtension (tautologicalCurve Y n β).1 ⟶
      (TauCeti.Stack.twoFiberProduct p q).comp catULift.{1})
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y.scheme))
    (hF : IsUniversalStableMapTargetAbsoluteLift.onComparison Y n β p q iU eAbs F)
    (hSliceU : IsSliceInclusion.{1, 0, 1, 1} (tautologicalCurve Y n β).1 iU)
    {W : Scheme.{0}}
    (z : (sliceExtension (tautologicalCurve Y n β).1).obj ⟨op W⟩)
    {u : (twoFibreProductStack p q).toSchPseudofunctor.obj ⟨op W⟩}
    (e : (eAbs.app ⟨op W⟩).toFunctor.obj z ≅ u) :
    ((F.app ⟨op W⟩).toFunctor.obj u).down.as =
      sliceExtensionTargetPoint Y n β ⟨op W⟩ z := by
  obtain ⟨k, x, ⟨φ⟩⟩ := exists_sliceLift_of_isSliceInclusion hSliceU z
  let T : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ := ⟨op (Over.mk k)⟩
  have hφ : (iU.app T).toFunctor.obj x ≅ z := φ
  have huniv : (((F.app ⟨op W⟩).toFunctor.obj u).down.as) =
      universalTargetCodomainPoint Y
        (((universalTargetMorphism Y n β).app T).toFunctor.obj x) := by
    let C0 := (twoFibreProductStack p q).toSchPseudofunctor.obj ⟨op W⟩
    let hφ' := (eAbs.app ⟨op W⟩).toFunctor.mapIso hφ
    have htd : @Iso (↥C0) C0.str
        ((eAbs.app ⟨op W⟩).toFunctor.obj ((iU.app T).toFunctor.obj x))
        ((eAbs.app ⟨op W⟩).toFunctor.obj z) := by
      refine { hom := ?_, inv := ?_, hom_inv_id := ?_, inv_hom_id := ?_ }
      · simpa only [ULiftHom.down_obj, ULiftHom.objDown] using hφ'.hom.down
      · simpa only [ULiftHom.down_obj, ULiftHom.objDown] using hφ'.inv.down
      · have h := congrArg (fun f => ULiftHom.down.map f) hφ'.hom_inv_id
        rw [ULiftHom.down.map_comp, ULiftHom.down.map_id] at h
        simpa only [ULiftHom.down_obj, ULiftHom.objDown, ULiftHom.down_map] using h
      · have h := congrArg (fun f => ULiftHom.down.map f) hφ'.inv_hom_id
        rw [ULiftHom.down.map_comp, ULiftHom.down.map_id] at h
        simpa only [ULiftHom.down_obj, ULiftHom.objDown, ULiftHom.down_map] using h
    have eUn : @Iso (↥C0) C0.str u
        ((eAbs.app ⟨op W⟩).toFunctor.obj z) := by
      refine { hom := ?_, inv := ?_, hom_inv_id := ?_, inv_hom_id := ?_ }
      · simpa only [ULiftHom.down_obj, ULiftHom.objDown] using e.symm.hom.down
      · simpa only [ULiftHom.down_obj, ULiftHom.objDown] using e.symm.inv.down
      · have h := congrArg (fun f => ULiftHom.down.map f) e.symm.hom_inv_id
        rw [ULiftHom.down.map_comp, ULiftHom.down.map_id] at h
        simpa only [ULiftHom.down_obj, ULiftHom.objDown, ULiftHom.down_map] using h
      · have h := congrArg (fun f => ULiftHom.down.map f) e.symm.inv_hom_id
        rw [ULiftHom.down.map_comp, ULiftHom.down.map_id] at h
        simpa only [ULiftHom.down_obj, ULiftHom.objDown, ULiftHom.down_map] using h
    have eiso : u ≅ (eAbs.app ⟨op W⟩).toFunctor.obj ((iU.app T).toFunctor.obj x) :=
      eUn ≪≫ htd.symm
    have hFiso := schemeStack_point_eq_of_iso F eiso
    have hpt := onComparison_point_eq Y n β p q iU eAbs F hF T x
    exact hFiso.trans hpt
  have htar : sliceExtensionTargetPoint Y n β ⟨op W⟩ z =
      universalTargetCodomainPoint Y
        (((universalTargetMorphism Y n β).app T).toFunctor.obj x) := by
    rw [sliceExtensionTargetPoint_eq_of_hom Y n β φ.inv]
    exact sliceExtensionTargetPoint_iU Y n β iU hSliceU (Over.mk k) x
  exact huniv.trans htar.symm

/-- For a stable-map point `u` over a scheme `W` and a section of the small curve family
attached to `u`, the tautological-curve point built from them maps under
`universalTargetMorphism` to the evaluation of `smallCurveMap` at that section. -/
theorem universalTargetMorphism_point_eq_smallCurveMap
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    [hClosed : (degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    (p₀ : (degreeStableMapProperty Y n β).fullsubcategory ⟶
      prestableCurveStack n (Spec (.of ℂ)))
    (mp : liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n (Spec (.of ℂ)) ≅
      degreeForgetfulMorphism Y n β)
    {W : Scheme.{0}} (k : W ⟶ Spec (.of ℂ))
    (u : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op (Over.mk k)⟩)
    (qpt : AlgSpace.ofScheme.obj W ⟶
      (MarkedCurveSections.familyOf (T := W)
        ((p₀.app ⟨op (Over.mk k)⟩).toFunctor.obj u)).space.left)
    (hqpt : qpt ≫ (MarkedCurveSections.familyOf (T := W)
        ((p₀.app ⟨op (Over.mk k)⟩).toFunctor.obj u)).space.hom =
      𝟙 (AlgSpace.ofScheme.obj W)) :
    let S : Scheme.{0} := Spec (.of ℂ)
    let P := degreeStableMapProperty Y n β
    let C := universalPrestableCurve.{0} n
    let U₀ := (tautologicalCurve Y n β).1
    let X : MarkedCurveSections.Family n W :=
      (p₀.app ⟨op (Over.mk k)⟩).toFunctor.obj u
    let σ : SplitEpi (MarkedCurveSections.familyOf (T := W) X).space.hom := ⟨qpt, hqpt⟩
    let snd : (C.over S).obj ⟨op (Over.mk k)⟩ :=
      Functor.elementsMk (MarkedCurveSections.sections n W) X σ
    let f : ((liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n S).app
          ⟨op (Over.mk k)⟩).toFunctor.obj u ⟶
        ((degreeForgetfulMorphism Y n β).app ⟨op (Over.mk k)⟩).toFunctor.obj u :=
      (mp.hom.as.app ⟨op (Over.mk k)⟩).toNatTrans.app u
    let g : ((degreeForgetfulMorphism Y n β).app ⟨op (Over.mk k)⟩).toFunctor.obj u ⟶
        ((liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n S).app
          ⟨op (Over.mk k)⟩).toFunctor.obj u :=
      (mp.inv.as.app ⟨op (Over.mk k)⟩).toNatTrans.app u
    let eIso : ((degreeForgetfulMorphism Y n β).app ⟨op (Over.mk k)⟩).toFunctor.obj u ≅
        (((liftStrongTrans.{1} (C.projectionOver S) ≫
          markedCurveStackLiftToFamilies n S).app ⟨op (Over.mk k)⟩).toFunctor.obj snd) :=
      ⟨g, f, by
        have h := congrArg (fun m => (m.as.app ⟨op (Over.mk k)⟩).toNatTrans.app u)
          mp.inv_hom_id
        exact h,
        by
        have h := congrArg (fun m => (m.as.app ⟨op (Over.mk k)⟩).toNatTrans.app u)
          mp.hom_inv_id
        exact h⟩
    let x : U₀.obj ⟨op (Over.mk k)⟩ := ⟨u, snd, eIso⟩
    universalTargetCodomainPoint Y
        (((universalTargetMorphism Y n β).app ⟨op (Over.mk k)⟩).toFunctor.obj x) =
      (smallCurveMap (sY := Y.structureMap) (S := S) (Y := Y.scheme) P p₀ mp
        (s := ⟨op (Over.mk k)⟩) u).app (op W) (qpt.hom.app (op W) (𝟙 W)) := by
  dsimp only
  dsimp only [universalTargetMorphism, universalTargetMorphismApp, Functor.toCatHom_toFunctor]
  rw [universalTargetCodomainPoint_of_ulift]
  rw [smallCurveMap_def]
  apply yoneda.map_injective
  simp only [yoneda.map_comp, yoneda.map_preimage]
  apply yonedaEquiv.injective
  simp only [yonedaEquiv_apply]
  rfl

/-- If a two-fibre-product point is isomorphic to the `eAbs`-image of a slice-extension
tautological-curve object `x`, then the point of `F` there equals the small-curve map value at
`x`, identified through the absolute-target comparison condition. -/
theorem stableMapCurvePointValue_of_preimage
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    [hClosed : (degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    (p₀ : (degreeStableMapProperty Y n β).fullsubcategory ⟶
      prestableCurveStack n (Spec (.of ℂ)))
    (mp : liftStrongTrans.{1} p₀ ≫
        markedCurveStackLiftToFamilies n (Spec (.of ℂ)) ≅
      degreeForgetfulMorphism Y n β)
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (iU : (tautologicalCurve Y n β).1 ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension (tautologicalCurve Y n β).1))
    (eAbs : sliceExtension (tautologicalCurve Y n β).1 ⟶
      (TauCeti.Stack.twoFiberProduct p q).comp catULift.{1})
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y.scheme))
    (hF : IsUniversalStableMapTargetAbsoluteLift.onComparison Y n β p q iU eAbs F)
    (hSliceU : IsSliceInclusion.{1, 0, 1, 1} (tautologicalCurve Y n β).1 iU)
    {T : Scheme.{0}} (k : T ⟶ Spec (.of ℂ))
    (x : (tautologicalCurve Y n β).1.obj ⟨op (Over.mk k)⟩)
    (u : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op (Over.mk k)⟩)
    (qpt : AlgSpace.ofScheme.obj T ⟶
      (MarkedCurveSections.familyOf
        ((p₀.app ⟨op (Over.mk k)⟩).toFunctor.obj u)).space.left)
    (_hqpt : qpt ≫
        (MarkedCurveSections.familyOf
          ((p₀.app ⟨op (Over.mk k)⟩).toFunctor.obj u)).space.hom =
      𝟙 (AlgSpace.ofScheme.obj T))
    {point : (twoFibreProductStack p q).toSchPseudofunctor.obj ⟨op T⟩}
    (e : (eAbs.app ⟨op T⟩).toFunctor.obj
        ((iU.app ⟨op (Over.mk k)⟩).toFunctor.obj x) ≅ point)
    (hx : universalTargetCodomainPoint Y
        (((universalTargetMorphism Y n β).app ⟨op (Over.mk k)⟩).toFunctor.obj x) =
      (smallCurveMap (sY := Y.structureMap) (S := Spec (.of ℂ)) (Y := Y.scheme)
        (degreeStableMapProperty Y n β) p₀ mp
        (s := ⟨op (Over.mk k)⟩) u).app (op T) (qpt.hom.app (op T) (𝟙 T))) :
    ((F.app ⟨op T⟩).toFunctor.obj point).down.as =
      (smallCurveMap (sY := Y.structureMap) (S := Spec (.of ℂ)) (Y := Y.scheme)
        (degreeStableMapProperty Y n β) p₀ mp
        (s := ⟨op (Over.mk k)⟩) u).app (op T) (qpt.hom.app (op T) (𝟙 T)) := by
  have hpre := onComparison_point_eq_of_iso Y n β p q iU eAbs F hF hSliceU
    (W := T) (z := (iU.app ⟨op (Over.mk k)⟩).toFunctor.obj x) (u := point) e
  change ((F.app ⟨op T⟩).toFunctor.obj point).down.as =
      sliceExtensionTargetPoint Y n β ⟨op (Over.mk k).left⟩
        ((iU.app ⟨op (Over.mk k)⟩).toFunctor.obj x) at hpre
  rw [sliceExtensionTargetPoint_iU Y n β iU hSliceU (Over.mk k) x] at hpre
  exact hpre.trans hx

end HodgeAtoms.Stack

end

