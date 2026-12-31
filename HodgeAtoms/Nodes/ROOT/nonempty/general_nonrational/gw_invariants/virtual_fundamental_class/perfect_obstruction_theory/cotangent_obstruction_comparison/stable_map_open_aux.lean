module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.stable_map_curve_point_value_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.slice_lift
public import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono.api

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

/-- Two morphisms from a presheaf to the representable presheaf of a scheme agree when they agree
on all points over all schemes. -/
theorem presheaf_ext_yoneda {P : SchemePresheaf.{u}} {Y : Scheme.{u}}
    {f g : P ⟶ yoneda.obj Y}
    (h : ∀ (W : Scheme.{u}) (x : P.obj (op W)), f.app (op W) x = g.app (op W) x) : f = g := by
  apply CategoryTheory.NatTrans.ext
  funext W
  apply ConcreteCategory.hom_ext
  intro x
  exact h W.unop x

/-- If two configurations of a stable-map 2-fibre-product point with slice lifts have the same
induced `Y`-points on every curve point of `R'`, then their `liftCurveMap` maps on the pulled-back
curve coincide. -/
theorem liftCurveMap_eq_of_pointwise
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
    (a₁ a₂ : (stableMapDMRealization Y n β).X.toSchPseudofunctor.obj ⟨op V⟩)
    (η₁ : (p.app ⟨op V⟩).toFunctor.obj a₁ ≅
      (h'.app ⟨op V⟩).toFunctor.obj (⟨⟨v⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op V⟩))
    (η₂ : (p.app ⟨op V⟩).toFunctor.obj a₂ ≅
      (h'.app ⟨op V⟩).toFunctor.obj (⟨⟨v⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op V⟩))
    (zM₁ : CategoricalPullback (p.app ⟨op V⟩).toFunctor (h'.app ⟨op V⟩).toFunctor)
    (ezM₁ : zM₁ ≅ ({ fst := a₁, snd := ⟨⟨v⟩⟩, iso := η₁ } :
      CategoricalPullback (p.app ⟨op V⟩).toFunctor (h'.app ⟨op V⟩).toFunctor))
    (hM_snd₁ : ((schemeStack T').toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
      (⟨⟨𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩) = zM₁.snd)
    (kV₁ : V ⟶ Spec (.of ℂ))
    (uV₁ : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op (Over.mk kV₁)⟩)
    (eV₁ : (iM.app ⟨op (Over.mk kV₁)⟩).toFunctor.obj uV₁ ≅ zM₁.fst)
    (zM₂ : CategoricalPullback (p.app ⟨op V⟩).toFunctor (h'.app ⟨op V⟩).toFunctor)
    (ezM₂ : zM₂ ≅ ({ fst := a₂, snd := ⟨⟨v⟩⟩, iso := η₂ } :
      CategoricalPullback (p.app ⟨op V⟩).toFunctor (h'.app ⟨op V⟩).toFunctor))
    (hM_snd₂ : ((schemeStack T').toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
      (⟨⟨𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩) = zM₂.snd)
    (kV₂ : V ⟶ Spec (.of ℂ))
    (uV₂ : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op (Over.mk kV₂)⟩)
    (eV₂ : (iM.app ⟨op (Over.mk kV₂)⟩).toFunctor.obj uV₂ ≅ zM₂.fst)
    (hpteq : ∀ (W : Scheme.{0}) (w : W ⟶ V) (z : R'.space.obj (op W))
      (hz : ((R'.equiv (op W)).obj (ULift.up (Discrete.mk z))).snd =
        (ULift.up (Discrete.mk (w ≫ v)) :
          (schemeStack T').toSchPseudofunctor.obj ⟨op W⟩)),
      stableMapInducedYPoint (moduli := stableMapDMRealization Y n β)
        (B := (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).X)
        (C := (StackOver.ofSlice ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCS).X)
        p q F h' V v a₁ η₁ R' W w z hz =
        stableMapInducedYPoint (moduli := stableMapDMRealization Y n β)
          (B := (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).X)
          (C := (StackOver.ofSlice ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCS).X)
          p q F h' V v a₂ η₂ R' W w z hz) :
    liftCurveMap (sY := Y.structureMap) (S := Spec (.of ℂ)) (Y := Y.scheme)
      (degreeStableMapProperty Y n β) p₀ mp iM iB p bCurve ib ip h'
      (⟨⟨𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩)
      v zM₁ hM_snd₁ kV₁ uV₁ eV₁ =
    liftCurveMap (sY := Y.structureMap) (S := Spec (.of ℂ)) (Y := Y.scheme)
      (degreeStableMapProperty Y n β) p₀ mp iM iB p bCurve ib ip h'
      (⟨⟨𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩)
      v zM₂ hM_snd₂ kV₂ uV₂ eV₂ := by
  let Dcurve : MarkedCurveFamily T' n := MarkedCurveSections.familyOf
    (((h' ≫ bCurve).app ⟨op T'⟩).toFunctor.obj
      (⟨⟨𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩))
  let d := Dcurve.space.hom.hom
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
  have hv1 := stableMapCurvePointValueHom Y n β p₀ mp hBG hBS hCG hCS iM iB iC p q bCurve ib ip
    iq hFullM hSliceB iU eAbs eπ ep' hSliceU hAbsEquivalence hCell F hF h' R' eR heR_base heR_sec
    v a₁ η₁ zM₁ ezM₁ hM_snd₁ kV₁ uV₁ eV₁
      (w := w) (z := z) (hz := hz) (pt_D := pt) (hpt_fst := hpt_fst) (hpt_snd := hpt_snd)
  have hv2 := stableMapCurvePointValueHom Y n β p₀ mp hBG hBS hCG hCS iM iB iC p q bCurve ib ip
    iq hFullM hSliceB iU eAbs eπ ep' hSliceU hAbsEquivalence hCell F hF h' R' eR heR_base heR_sec
    v a₂ η₂ zM₂ ezM₂ hM_snd₂ kV₂ uV₂ eV₂
      (w := w) (z := z) (hz := hz) (pt_D := pt) (hpt_fst := hpt_fst) (hpt_snd := hpt_snd)
  calc
    (liftCurveMap (sY := Y.structureMap) (S := Spec (.of ℂ)) (Y := Y.scheme)
      (degreeStableMapProperty Y n β) p₀ mp iM iB p bCurve ib ip h'
      (⟨⟨𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩)
      v zM₁ hM_snd₁ kV₁ uV₁ eV₁).app (op W) pt
      = (stableMapInducedYPoint (moduli := stableMapDMRealization Y n β)
          (B := (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).X)
          (C := (StackOver.ofSlice ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCS).X)
          p q F h' V v a₁ η₁ R' W w z hz).down.as := hv1.symm
    _ = (stableMapInducedYPoint (moduli := stableMapDMRealization Y n β)
          (B := (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).X)
          (C := (StackOver.ofSlice ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCS).X)
          p q F h' V v a₂ η₂ R' W w z hz).down.as :=
        congrArg (fun x => x.down.as) (hpteq W w z hz)
    _ = (liftCurveMap (sY := Y.structureMap) (S := Spec (.of ℂ)) (Y := Y.scheme)
      (degreeStableMapProperty Y n β) p₀ mp iM iB p bCurve ib ip h'
      (⟨⟨𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩)
      v zM₂ hM_snd₂ kV₂ uV₂ eV₂).app (op W) pt := hv2

end HodgeAtoms.Stack
