module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.slice_extension.fiber_core_public.g
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.stable_map_universal_open_property
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.stable_map_universal_open_property.clause_one
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.stable_map_universal_open_property.clause_two
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.stable_map_curve_point_value_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.stable_map_curve_space_section_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.stable_map_universal_open_property.curve_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.stable_map_open_aux
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.stable_map_universal_open_property.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.representing_space_lfp

public noncomputable section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

set_option backward.isDefEq.respectTransparency false in
/-- The Hom representation and the universal point formula imply both openness
clauses for a fixed comparison. -/
theorem stableMapUniversalOpenProperty_of_comparison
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
    (Mabs : SchPseudofunctor.{0})
    (hM : Mabs = (stableMapDMRealization Y n β).X.toSchPseudofunctor)
    (iM : (degreeStableMapProperty Y n β).fullsubcategory ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        Mabs)
    (iB : prestableCurveStack n (Spec (.of ℂ)) ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension (prestableCurveStack n (Spec (.of ℂ)))))
    (iC : (universalPrestableCurve.{0} n).over (Spec (.of ℂ)) ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension ((universalPrestableCurve.{0} n).over (Spec (.of ℂ)))))
    (p : Mabs ⟶
      sliceExtension (prestableCurveStack n (Spec (.of ℂ))))
    (q : sliceExtension ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) ⟶
      sliceExtension (prestableCurveStack n (Spec (.of ℂ))))
    (bCurve : sliceExtension (prestableCurveStack n (Spec (.of ℂ))) ⟶ markedCurveStack.{0} n)
    (ib : iB ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft bCurve ≅
      𝟙 (prestableCurveStack n (Spec (.of ℂ))))
    (ip : iM ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft p ≅ p₀ ≫ iB)
    (iq : iC ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft q ≅
      (universalPrestableCurve.{0} n).projectionOver (Spec (.of ℂ)) ≫ iB)
    (hFullM : ∀ W' (k : W' ⟶ Spec (.of ℂ)),
      (iM.app ⟨op (Over.mk k)⟩).toFunctor.Full)
    (hSliceC : IsSliceInclusion.{1, 0, 0, 1} ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) iC)
    (hFaithful : ∀ T : Scheme.{0}, (p.app ⟨op T⟩).toFunctor.Faithful)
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
    (hFamily : ∀ (T : Scheme.{0}) (t : (schemeStack T).toSchPseudofunctor ⟶ sliceExtension (prestableCurveStack n (Spec (.of ℂ)))),
      let idT : (schemeStack T).toSchPseudofunctor.obj ⟨op T⟩ := ⟨⟨𝟙 T⟩⟩
      let baseFamily := (t.app ⟨op T⟩).toFunctor.obj idT
      let g := SliceExtension.g baseFamily
      let tCurve := t ≫ bCurve
      let D := MarkedCurveSections.familyOf ((tCurve.app ⟨op T⟩).toFunctor.obj idT)
      let tests := Over.post (X := T) (yoneda : Scheme.{0} ⥤ SchemePresheaf.{0})
      let d := D.space.hom.hom
      let domains := tests ⋙ Over.pullback d ⋙ Over.map (d ≫ yoneda.map g)
      let target := Over.mk (yoneda.map Y.structureMap)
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
            ∃ (k : V.left ⟶ (Spec (.of ℂ)))
              (u : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op (Over.mk k)⟩)
              (e : (iM.app ⟨op (Over.mk k)⟩).toFunctor.obj u ≅ z.fst)
              (h : ((schemeStack T).toSchPseudofunctor.map v).toFunctor.obj idT = z.snd),
              let s := (⟨op (Over.mk k)⟩ : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ)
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
                yoneda.map (F.map ≫ pullback.fst Y.structureMap k))
    :
    let B := (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).X
    let C' := (StackOver.ofSlice ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCS).X
    let pM : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B :=
      Eq.rec (motive := fun X _ => X ⟶ B.toSchPseudofunctor)
        (p : Mabs ⟶ B.toSchPseudofunctor) hM
    let qC : StackInGroupoids.Hom C' B := q
    let hU : TauCeti.Stack.twoFiberProduct p q = TauCeti.Stack.twoFiberProduct pM qC :=
      (fun {A D : SchPseudofunctor.{0}} (h : A = D) (a : A ⟶ B.toSchPseudofunctor) =>
        show TauCeti.Stack.twoFiberProduct a qC = TauCeti.Stack.twoFiberProduct
          (Eq.rec (motive := fun X _ => X ⟶ B.toSchPseudofunctor) a h) qC from by
          cases h
          rfl) hM p
    let eAbsM : sliceExtension (tautologicalCurve Y n β).1 ⟶
        (TauCeti.Stack.twoFiberProduct pM qC).comp catULift.{1} :=
      cast (congrArg (fun V : SchPseudofunctor.{0} =>
        sliceExtension (tautologicalCurve Y n β).1 ⟶ V.comp catULift.{1}) hU) eAbs
    ∀ (F : StackInGroupoids.Hom
      (twoFibreProductStack
        (Y := (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).X)
        (Z := (StackOver.ofSlice ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCS).X)
        (pM : StackInGroupoids.Hom (stableMapDMRealization Y n β).X
          (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).X)
        (q : StackInGroupoids.Hom
          (StackOver.ofSlice ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCS).X
          (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).X))
      (schemeStack Y.scheme))
    (_hF : IsUniversalStableMapTargetAbsoluteLift.onComparison Y n β
      (B := (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).X)
      (C := (StackOver.ofSlice ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCS).X)
      (pM : StackInGroupoids.Hom (stableMapDMRealization Y n β).X
        (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).X)
      (q : StackInGroupoids.Hom
        (StackOver.ofSlice ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCS).X
        (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).X)
      iU eAbsM F),
    stableMapUniversalOpenProperty Y.structureMap
      (moduli := stableMapDMRealization Y n β)
      (B := (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).X)
      (C := (StackOver.ofSlice ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCS).X)
      pM q (StackOver.ofSlice ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCS).toBase F := by
  subst Mabs
  intro B C' pM qC hU eAbsM F hF
  have hIdent : sliceExtension (degreeStableMapProperty Y n β).fullsubcategory =
      (stableMapDMRealization Y n β).X.toSchPseudofunctor := congrArg sliceExtension rfl
  have hOne := @stableMapUniversalOpenProperty_clauseOne_of_hlift _ _ Y.structureMap n
    (degreeStableMapProperty Y n β) hClosed p₀ mp
    (sliceExtension ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))))
  have hTwo := @stableMapUniversalOpenProperty_clauseTwo _ _ Y.structureMap n
    (degreeStableMapProperty Y n β) hClosed p₀ mp
    (sliceExtension ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))))
  rw [hIdent] at hOne hTwo
  classical
  rw [stableMapUniversalOpenProperty_iff]
  intro T' h' v' hv' R'
  let idT' : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩ := ⟨⟨𝟙 T'⟩⟩
  let D := MarkedCurveSections.familyOf (((h' ≫ bCurve).app ⟨op T'⟩).toFunctor.obj idT')
  have hIso := @stableMapCurveSpaceSectionIso n (Spec (.of ℂ)) iC iB q bCurve ib iq
    hSliceC hSliceB T' h' R'
  let eR := Classical.choose hIso
  have heR := Classical.choose_spec hIso
  have heR_base := heR.1
  have heR_sec := heR.2
  refine ⟨?_, ?_⟩
  · intro V v a₁ a₂ η₁ η₂ hpteq
    refine hOne iM iB p q bCurve ib ip hFaithful h' R' eR heR_base
      hFamily V v a₁ a₂ η₁ η₂ ?_
    intro zM₁ hM_snd₁ kV₁ uV₁ eV₁ ezM₁ zM₂ hM_snd₂ kV₂ uV₂ eV₂ ezM₂ W w z pt_D
      _hpt_fst _hpt_snd
    have heq := @liftCurveMap_eq_of_pointwise Y n β hClosed p₀ mp hBG hBS hCG hCS iM iB iC p q bCurve ib ip
      iq hFullM hSliceB iU eAbs eπ ep' hSliceU hAbsEquivalence hCell F hF T' h' R' eR heR_base heR_sec
      V v a₁ a₂ η₁ η₂ zM₁ ezM₁ hM_snd₁ kV₁ uV₁ eV₁ zM₂ ezM₂ hM_snd₂ kV₂ uV₂ eV₂ hpteq
    exact congrArg (fun m => m.app (op W) pt_D) heq
  · have hg : SliceExtension.g ((h'.app ⟨op T'⟩).toFunctor.obj idT') = v' := by
      refine sliceExtension_g_of_curveSpaceRep q h' R' D eR heR_base v' ?_
      intro W x
      have hx : x.snd.down.as ≫ v' = SliceExtension.g x.fst :=
        Discrete.eq_of_hom ((hv'.hom.as.app ⟨op W⟩).toNatTrans.app x)
      exact (sliceExtension_g_app iC hSliceC iB hSliceB
        ((universalPrestableCurve.{0} n).projectionOver (Spec (.of ℂ))) q iq x.fst).trans hx.symm
    refine hTwo iM iB p q bCurve ib ip hFaithful h' R' eR heR_base
      hFamily v' hg (fun V v a η => stableMapInducedYPoint
        (moduli := stableMapDMRealization Y n β)
        (B := (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).X)
        (C := (StackOver.ofSlice ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCS).X)
        p q F h' V v a η R') ?_
    intro V v a η zM ezM hM_snd kV uV eV W w z hz pt hfst hsnd
    exact stableMapCurvePointValueHom Y n β p₀ mp hBG hBS hCG hCS iM iB iC p q bCurve ib ip
      iq hFullM hSliceB iU eAbs eπ ep' hSliceU hAbsEquivalence hCell F hF h' R' eR heR_base heR_sec
      v a η zM ezM hM_snd kV uV eV (w := w) (z := z) (hz := hz)
      (pt_D := pt) (hpt_fst := hfst) (hpt_snd := hsnd)

end HodgeAtoms.Stack
