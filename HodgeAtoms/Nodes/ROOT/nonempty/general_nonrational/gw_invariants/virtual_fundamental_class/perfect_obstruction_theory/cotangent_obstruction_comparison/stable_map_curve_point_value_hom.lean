module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.stable_map_curve_point_value_eval
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.stable_map_curve_point_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.stable_map_curve_space_section_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.slice_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.tautological_curve_public.tautologicalCurve

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

/-- The `Y`-valued point over `W` induced through `F` by a moduli point `a` over `V`
together with a curve point `z` of the representing space of `q` over `W`. -/
def stableMapInducedYPoint {S Y : Scheme.{u}} {moduli : StackOver S}
    {B C : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom moduli.X B) (q : StackInGroupoids.Hom C B)
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y))
    {T' : Scheme.{u}} (h' : StackInGroupoids.Hom (schemeStack T') B)
    (V : Scheme.{u}) (v : V ⟶ T')
    (a : moduli.X.toSchPseudofunctor.obj ⟨op V⟩)
    (η : (p.app ⟨op V⟩).toFunctor.obj a ≅
      (h'.app ⟨op V⟩).toFunctor.obj
        (ULift.up (Discrete.mk v) : (schemeStack T').toSchPseudofunctor.obj ⟨op V⟩))
    (R' : SpaceRep q h')
    (W : Scheme.{u}) (w : W ⟶ V) (z : R'.space.obj (op W))
    (hz : ((R'.equiv (op W)).obj (ULift.up (Discrete.mk z))).snd =
      (ULift.up (Discrete.mk (w ≫ v)) :
        (schemeStack T').toSchPseudofunctor.obj ⟨op W⟩)) :
    (schemeStack Y).toSchPseudofunctor.obj ⟨op W⟩ := by
  let wz := (R'.equiv (op W)).obj (ULift.up (Discrete.mk z))
  let restrictM := (moduli.X.toSchPseudofunctor.map w.op.toLoc).toFunctor
  let restrictB := (B.toSchPseudofunctor.map w.op.toLoc).toFunctor
  let ptv : (schemeStack T').toSchPseudofunctor.obj ⟨op V⟩ :=
    ULift.up (Discrete.mk v)
  let ept : ((schemeStack T').toSchPseudofunctor.map w.op.toLoc).toFunctor.obj ptv ≅
      wz.snd :=
    eqToIso hz.symm
  let cell := (Cat.Hom.toNatIso (p.naturality w.op.toLoc)).app a ≪≫
    restrictB.mapIso η ≪≫
    ((Cat.Hom.toNatIso (h'.naturality w.op.toLoc)).app ptv).symm ≪≫
    (h'.app ⟨op W⟩).toFunctor.mapIso ept ≪≫ wz.iso.symm
  let point : (TauCeti.Stack.twoFiberProduct.{u + 1, u} p q).obj ⟨op W⟩ :=
    ⟨restrictM.obj a, wz.fst, cell⟩
  exact (F.app ⟨op W⟩).toFunctor.obj point

/-- Pointwise evaluation compatibility (`hval`) in the `StackInGroupoids.Hom` form: for the
universal stable-map comparison square with stacks `B` and `C` equal to the slice stacks of the
prestable and universal curve stacks, maps `p`, `q` over `StackInGroupoids.Hom`, and a target
morphism `F` over the fibre product stack, evaluating `F` at the induced point equals evaluating
`liftCurveMap` at the pullback point. -/
theorem stableMapCurvePointValueHom
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    [hClosed : (degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    (p₀ : (degreeStableMapProperty Y n β).fullsubcategory ⟶
      prestableCurveStack n (Spec (.of ℂ)))
    (mp : liftStrongTrans.{1} p₀ ≫
        markedCurveStackLiftToFamilies n (Spec (.of ℂ)) ≅
      degreeForgetfulMorphism Y n β)
    (hBG : ∀ T : (Over (Spec (.of ℂ)))ᵒᵖ, IsGroupoid ((prestableCurveStack n (Spec (.of ℂ))).obj ⟨T⟩))
    (hBS : (prestableCurveStack n (Spec (.of ℂ))).IsStack
      (Scheme.fppfTopology.over (Spec (.of ℂ))))
    (hCG : ∀ T : (Over (Spec (.of ℂ)))ᵒᵖ,
      IsGroupoid (((universalPrestableCurve.{0} n).over (Spec (.of ℂ))).obj ⟨T⟩))
    (hCS : ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))).IsStack
      (Scheme.fppfTopology.over (Spec (.of ℂ))))
    (iM : (degreeStableMapProperty Y n β).fullsubcategory ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (stableMapDMRealization Y n β).X.toSchPseudofunctor)
    (iB : prestableCurveStack n (Spec (.of ℂ)) ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension (prestableCurveStack n (Spec (.of ℂ)))))
    (iC : (universalPrestableCurve.{0} n).over (Spec (.of ℂ)) ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension ((universalPrestableCurve.{0} n).over (Spec (.of ℂ)))))
    (p : (stableMapDMRealization Y n β).X.toSchPseudofunctor ⟶
      sliceExtension (prestableCurveStack n (Spec (.of ℂ))))
    (q : sliceExtension ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) ⟶
      sliceExtension (prestableCurveStack n (Spec (.of ℂ))))
    (bCurve : sliceExtension (prestableCurveStack n (Spec (.of ℂ))) ⟶ markedCurveStack.{0} n)
    (ib : iB ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft bCurve ≅
      𝟙 (prestableCurveStack n (Spec (.of ℂ))))
    (ip : iM ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft p ≅ p₀ ≫ iB)
    (iq : iC ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft q ≅
      (universalPrestableCurve.{0} n).projectionOver (Spec (.of ℂ)) ≫ iB)
    (hFullM : ∀ (W : Scheme.{0}) (k : W ⟶ Spec (.of ℂ)),
      (iM.app ⟨op (Over.mk k)⟩).toFunctor.Full)
    (hSliceB : IsSliceInclusion.{1, 0, 0, 1} (prestableCurveStack n (Spec (.of ℂ))) iB)
    (iU : (tautologicalCurve Y n β).1 ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension (tautologicalCurve Y n β).1))
    (eAbs : sliceExtension (tautologicalCurve Y n β).1 ⟶
      (TauCeti.Stack.twoFiberProduct p q).comp catULift.{1})
    (eπ : ∀ T : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ,
      (iU ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft
        (eAbs ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst p q))).app T ≅
      ((tautologicalCurve Y n β).2 ≫ liftStrongTrans.{1} iM).app T)
    (ep' : ∀ T : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ,
      (iU ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft
        (eAbs ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.snd p q))).app T ≅
      (TauCeti.Stack.twoFiberProduct.snd.{0, 1, 0, 1} (degreeForgetfulMorphism Y n β)
        (liftStrongTrans.{1} ((universalPrestableCurve.{0} n).projectionOver (Spec (.of ℂ))) ≫
          markedCurveStackLiftToFamilies n (Spec (.of ℂ))) ≫ liftStrongTrans.{1} iC).app T)
    (hSliceU : IsSliceInclusion.{1, 0, 1, 1} (tautologicalCurve Y n β).1 iU)
    (hAbsEquivalence : ∀ T : Scheme.{0}, (eAbs.app ⟨op T⟩).toFunctor.IsEquivalence)
    (hCell :
      ∀ (T : Over (Spec (.of ℂ))) (x : (tautologicalCurve Y n β).1.obj ⟨op T⟩),
        let t := (⟨op T⟩ : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ)
        let b := (⟨op T.left⟩ : LocallyDiscrete Scheme.{0}ᵒᵖ)
        let y : (TauCeti.Stack.twoFiberProduct p q).obj b :=
          (eAbs.app b).toFunctor.obj ((iU.app t).toFunctor.obj x)
        ∃ m : (p₀.app t).toFunctor.obj x.fst ≅
            (((universalPrestableCurve.{0} n).projectionOver (Spec (.of ℂ))).app t).toFunctor.obj x.snd,
          ((markedCurveStackLiftToFamilies n (Spec (.of ℂ))).app t).toFunctor.map
              (ULiftHom.up.map m.hom) =
            (mp.hom.as.app t).toNatTrans.app x.fst ≫ x.iso.hom ∧
          ((twoFibreProductComm p q).hom.as.app b).toNatTrans.app y ≫
              (q.app b).toFunctor.map ((ep' t).hom.toNatTrans.app x).down ≫
              (iq.hom.as.app t).toNatTrans.app x.snd =
            (p.app b).toFunctor.map ((eπ t).hom.toNatTrans.app x).down ≫
              (ip.hom.as.app t).toNatTrans.app x.fst ≫ (iB.app t).toFunctor.map m.hom)
    (F : StackInGroupoids.Hom
      (twoFibreProductStack
        (Y := (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).X)
        (Z := (StackOver.ofSlice ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCS).X)
        (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X
          (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).X)
        (q : StackInGroupoids.Hom
          (StackOver.ofSlice ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCS).X
          (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).X))
      (schemeStack Y.scheme))
    (hF : IsUniversalStableMapTargetAbsoluteLift.onComparison Y n β
      (B := (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).X)
      (C := (StackOver.ofSlice ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCS).X)
      (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X
        (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).X)
      (q : StackInGroupoids.Hom
        (StackOver.ofSlice ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCS).X
        (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).X)
      iU eAbs F)
    {T' : Scheme.{0}}
    (h' : (schemeStack T').toSchPseudofunctor ⟶
      sliceExtension (prestableCurveStack n (Spec (.of ℂ))))
    (R' : SpaceRep q h')
    (eR : R'.space ≅
      (MarkedCurveSections.familyOf
        (((h' ≫ bCurve).app ⟨op T'⟩).toFunctor.obj
          (⟨⟨𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩))).space.left.obj)
    (heR_base : eR.hom ≫
      (MarkedCurveSections.familyOf
        (((h' ≫ bCurve).app ⟨op T'⟩).toFunctor.obj
          (⟨⟨𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩))).space.hom.hom = R'.toBase)
    (heR_sec :
      let idT' : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩ := ⟨⟨𝟙 T'⟩⟩
      let Ccurve := MarkedCurveSections.familyOf (((h' ≫ bCurve).app ⟨op T'⟩).toFunctor.obj idT')
      ∀ (W : Scheme.{0}) (z : R'.space.obj (op W))
        (vW : W ⟶ T'), R'.toBase.app (op W) z = vW →
        ∀ (h_snd : ((schemeStack T').toSchPseudofunctor.map vW.op.toLoc).toFunctor.obj idT' =
          ((R'.equiv (op W)).obj ⟨⟨z⟩⟩).snd)
        (k : W ⟶ Spec (.of ℂ))
        (c₀ : ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))).obj ⟨op (Over.mk k)⟩)
        (ec : (iC.app ⟨op (Over.mk k)⟩).toFunctor.obj c₀ ≅ ((R'.equiv (op W)).obj ⟨⟨z⟩⟩).fst)
        (pt : (Limits.pullback Ccurve.space.hom.hom (yoneda.map vW)).obj (op W)),
        (Limits.pullback.fst Ccurve.space.hom.hom (yoneda.map vW)).app (op W) pt =
          eR.hom.app (op W) z →
        (Limits.pullback.snd Ccurve.space.hom.hom (yoneda.map vW)).app (op W) pt = 𝟙 W →
        (MarkedCurveSections.familyHom
          (fibreCurveComparison q bCurve h' vW idT' ((R'.equiv (op W)).obj ⟨⟨z⟩⟩) h_snd ≫
            (bCurve.app ⟨op W⟩).toFunctor.map ((q.app ⟨op W⟩).toFunctor.map ec.inv) ≫
            liftCurveComparison ((universalPrestableCurve.{0} n).projectionOver (Spec (.of ℂ)))
              iC iB q bCurve ib iq (s := ⟨op (Over.mk k)⟩) c₀)).left.hom.app (op W) pt =
          c₀.val.section_.hom.app (op W) (𝟙 W))
    {V : Scheme.{0}} (v : V ⟶ T')
    (a : (stableMapDMRealization Y n β).X.toSchPseudofunctor.obj ⟨op V⟩)
    (η : (p.app ⟨op V⟩).toFunctor.obj a ≅
      (h'.app ⟨op V⟩).toFunctor.obj (⟨⟨v⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op V⟩))
    (zM : CategoricalPullback (p.app ⟨op V⟩).toFunctor (h'.app ⟨op V⟩).toFunctor)
    (ezM : zM ≅ ({ fst := a, snd := ⟨⟨v⟩⟩, iso := η } :
      CategoricalPullback (p.app ⟨op V⟩).toFunctor (h'.app ⟨op V⟩).toFunctor))
    (hM_snd : ((schemeStack T').toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
      (⟨⟨𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩) = zM.snd)
    (kV : V ⟶ Spec (.of ℂ))
    (uV : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op (Over.mk kV)⟩)
    (eV : (iM.app ⟨op (Over.mk kV)⟩).toFunctor.obj uV ≅ zM.fst)
    {W : Scheme.{0}} (w : W ⟶ V) (z : R'.space.obj (op W))
    (hz : ((R'.equiv (op W)).obj ⟨⟨z⟩⟩).snd =
      (⟨⟨w ≫ v⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op W⟩))
    (pt_D : (Limits.pullback (yoneda.map v)
      (MarkedCurveSections.familyOf
        (((h' ≫ bCurve).app ⟨op T'⟩).toFunctor.obj
          (⟨⟨𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩))).space.hom.hom).obj (op W))
    (hpt_fst : (Limits.pullback.fst (yoneda.map v)
      (MarkedCurveSections.familyOf
        (((h' ≫ bCurve).app ⟨op T'⟩).toFunctor.obj
          (⟨⟨𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩))).space.hom.hom).app (op W) pt_D = w)
    (hpt_snd : (Limits.pullback.snd (yoneda.map v)
      (MarkedCurveSections.familyOf
        (((h' ≫ bCurve).app ⟨op T'⟩).toFunctor.obj
          (⟨⟨𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩))).space.hom.hom).app (op W) pt_D =
      eR.hom.app (op W) z) :
    (stableMapInducedYPoint (moduli := stableMapDMRealization Y n β)
      (B := (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).X)
      (C := (StackOver.ofSlice ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCS).X)
      (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X
        (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).X)
      (q : StackInGroupoids.Hom
        (StackOver.ofSlice ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCS).X
        (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).X)
      F h' V v a η R' W w z hz).down.as =
      (liftCurveMap (sY := Y.structureMap) (S := Spec (.of ℂ)) (Y := Y.scheme)
        (degreeStableMapProperty Y n β) p₀ mp iM iB p bCurve ib ip h'
        (⟨⟨𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩)
        v zM hM_snd kV uV eV).app (op W) pt_D := by
  unfold stableMapInducedYPoint
  exact stableMapCurvePointValue Y n β p₀ mp hBG hBS hCG hCS iM iB iC p q bCurve ib ip iq
    hFullM hSliceB iU eAbs eπ ep' hSliceU hAbsEquivalence hCell F hF h' R' eR heR_base heR_sec
    v a η zM ezM hM_snd kV uV eV w z hz pt_D hpt_fst hpt_snd

end HodgeAtoms.Stack
