module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.universal_stable_marked_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.stable_marked_curve_forgetful_data_over_complex.section_step
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.stable_marked_curve_forgetful_data_over_complex.point_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.stable_marked_curve_forgetful_data_over_complex.universal_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_forward_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_section_inverse
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence.frame_pullback_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.constant_marked_map_homological_degree_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.point_normalization.analytic_fundamental_class_public.complexSpecIdentity_isProjective
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.reindex_perm
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.api
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkFiberDescription
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkFiberDescription.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.stable_marked_curve_forgetful_data_over_complex.upgrade

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- The universal stable family with an arbitrarily chosen first marking gives the
universal curve by contracting that marking. Retain both the contraction and the section. -/
@[blueprint "HodgeAtoms.Stack.stableMarkedCurve_contraction_chart"]
theorem stableMarkedCurve_contraction_chart (r : ℕ) (hr : 3 ≤ r)
    (M' : Over (Spec (.of ℂ))) (U' : universalStableMarkedCurve M' (r + 1))
    (M : Over (Spec (.of ℂ))) (U : universalStableMarkedCurve M r)
    (σ : Equiv.Perm (Fin (r+1))) :
    let P := (U'.family.obj.of.obj.reindex σ.toEmbedding).curve
    let D := U.family.obj.of.obj.curve
    ∃ (e : M' ≅ Over.mk (D.toBase ≫ M.hom))
      (W : (stableMapSlicePseudofunctor (𝟙 (Spec (.of ℂ))) r).obj ⟨op M'⟩),
      let Q := W.obj.of.obj.curve
      ∃ (q : P.total ⟶ Q.total) (hq : q ≫ Q.toBase = P.toBase)
        (δ : M'.left ⟶ Q.total) (hδ : δ ≫ Q.toBase = 𝟙 _)
        (k : Q.total ⟶ D.total),
        IsPullback k Q.toBase D.toBase (e.hom.left ≫ D.toBase) ∧
        δ ≫ k = e.hom.left ∧
        (∀ i, Q.marking i ≫ k = (e.hom.left ≫ D.toBase) ≫ D.marking i) ∧
        (extraMarkFiberDescription (Nat.succ_pos r)
          (PrestableMap.const (q := 𝟙 M'.left) P (𝟙 _) (by simp))
          (PrestableMap.const (q := 𝟙 M'.left) Q (𝟙 _) (by simp)) (Iso.refl _) q hq δ hδ) ∧
        ∀ (T : Over (Spec (.of ℂ))) (a : T ⟶ M'),
          ∃ (P' : PointedPrestableFamily T.left (r+1)) (Q' : PointedPrestableFamily T.left r)
            (l : P'.total ⟶ P.total) (v : Q'.total ⟶ D.total)
            (c : P'.total ⟶ Q'.total) (hc : c ≫ Q'.toBase = P'.toBase)
            (s : T.left ⟶ Q'.total) (hs : s ≫ Q'.toBase = 𝟙 _),
            GenusZero P'.toBase ∧ GenusZero Q'.toBase ∧
            IsPullback l P'.toBase P.toBase a.left ∧
            (∀ i, P'.marking i ≫ l = a.left ≫ P.marking i) ∧
            IsPullback v Q'.toBase D.toBase ((a.left ≫ e.hom.left) ≫ D.toBase) ∧
            (∀ i, Q'.marking i ≫ v = ((a.left ≫ e.hom.left) ≫ D.toBase) ≫ D.marking i) ∧
            s ≫ v = a.left ≫ e.hom.left ∧
            extraMarkFiberDescription (Nat.succ_pos r)
              (PrestableMap.const (q := 𝟙 T.left) P' (𝟙 _) (by simp))
              (PrestableMap.const (q := 𝟙 T.left) Q' (𝟙 _) (by simp)) (Iso.refl _) c hc s hs := by
  intro P D
  classical
  have : IsProjective (𝟙 (Spec (.of ℂ))) := complexSpecIdentity_isProjective
  let Y : SmoothProjectiveComplexVariety :=
    { scheme := Spec (.of ℂ)
      structureMap := 𝟙 _ }
  -- a stable marked curve is a stable map of degree zero to the point
  have hdeg : ∀ (n : ℕ) (T : Over (Spec (.of ℂ)))
      (ξ : MarkedMapObject (𝟙 (Spec (.of ℂ))) T.hom n), PrestableMap.IsStableMap ξ.of.obj →
      (degreeStableMapProperty Y n 0).prop ⟨op T⟩ ξ := by
    intro n T ξ hξ
    refine degreeStableMapProperty_intro (Y := Y) (n := n) (β := 0) (T := ⟨op T⟩) (ξ := ξ) ?_
      (stableMapObjectProperty_prop_iff.mpr hξ)
    refine constantMarkedMap_homologicalDegreeZero (𝟙 (Spec (.of ℂ))) T ξ
      (inv (pullback.snd (𝟙 (Spec (.of ℂ))) T.hom)) ?_
    rw [← cancel_mono (pullback.snd (𝟙 (Spec (.of ℂ))) T.hom), Category.assoc, IsIso.inv_hom_id,
      Category.comp_id]
    exact ξ.of.obj.w
  have hst : ∀ (n : ℕ) (T : Over (Spec (.of ℂ)))
      (G : ((degreeStableMapProperty Y n 0).prop ⟨op T⟩).FullSubcategory),
      PrestableMap.IsStableMap (show MarkedMapObject (𝟙 (Spec (.of ℂ))) T.hom n from
        G.obj).of.obj :=
    fun n T G => stableMapObjectProperty_prop_iff.mp
      (degreeStableMapProperty_stable (Y := Y) (n := n) (β := 0) G.property)
  -- forgetting the first marking, with its section, is an equivalence
  have h4 : (0 : AlgebraicTopology.Singular.IntegralSingularHomology 2
      (ComplexPoint (Over.mk Y.structureMap))) ≠ 0 ∨ 4 ≤ r + 1 := Or.inr (by omega)
  obtain ⟨Φ, ρ, hfib, hprop, hbase⟩ := qstab2ForwardSection Y 0 r h4
  have heq : ∀ S, (Φ S).IsEquivalence :=
    qstab2SectionInverse Y 0 r h4 Φ ρ (fun S η =>
      ⟨hfib S η, (hprop S η).1, (hprop S η).2.1, (hprop S η).2.2.1⟩)
  have hU'st : PrestableMap.IsStableMap U'.family.obj.of.obj :=
    stableMapObjectProperty_prop_iff.mp U'.family.property
  have hUst : PrestableMap.IsStableMap U.family.obj.of.obj :=
    stableMapObjectProperty_prop_iff.mp U.family.property
  let F₀ : ((degreeStableMapProperty Y (r + 1) 0).prop ⟨op M'⟩).FullSubcategory :=
    ⟨(⟨⟨U'.family.obj.of.obj.reindex σ.toEmbedding, U'.family.obj.of.property⟩⟩ :
        MarkedMapObject (𝟙 (Spec (.of ℂ))) M'.hom (r + 1)),
      hdeg (r + 1) M' _ (isStableMap_reindex_perm _ σ hU'st)⟩
  let U₀ : ((degreeStableMapProperty Y r 0).prop ⟨op M⟩).FullSubcategory :=
    ⟨U.family.obj, hdeg r M U.family.obj hUst⟩
  -- pullbacks of stable marked curves
  have hpull : ∀ (n : ℕ) (T S : Over (Spec (.of ℂ))) (a : T ⟶ S)
      (G : ((degreeStableMapProperty Y n 0).prop ⟨op S⟩).FullSubcategory),
      ∃ (G' : ((degreeStableMapProperty Y n 0).prop ⟨op T⟩).FullSubcategory)
        (h : (show MarkedMapObject (𝟙 (Spec (.of ℂ))) T.hom n from G'.obj).of.obj.curve.total ⟶
          (show MarkedMapObject (𝟙 (Spec (.of ℂ))) S.hom n from G.obj).of.obj.curve.total),
        IsPullback h
            (show MarkedMapObject (𝟙 (Spec (.of ℂ))) T.hom n from G'.obj).of.obj.curve.toBase
            (show MarkedMapObject (𝟙 (Spec (.of ℂ))) S.hom n from G.obj).of.obj.curve.toBase
            a.left ∧
          ∀ i, (show MarkedMapObject (𝟙 (Spec (.of ℂ))) T.hom n from
              G'.obj).of.obj.curve.marking i ≫ h =
            a.left ≫ (show MarkedMapObject (𝟙 (Spec (.of ℂ))) S.hom n from
              G.obj).of.obj.curve.marking i := by
    intro n T S a G
    let X : MarkedMapObject (𝟙 (Spec (.of ℂ))) S.hom n := G.obj
    have := degreeStableMapProperty_isClosed Y n 0
    have hG : (degreeStableMapProperty Y n 0).prop ⟨op T⟩
        ((markedMapPull (𝟙 (Spec (.of ℂ))) n a).obj X) := by
      have h := (degreeStableMapProperty Y n 0).map_obj G.property a.op.toLoc
      exact (markedMapSlicePseudofunctor_map_obj (𝟙 (Spec (.of ℂ))) n a X) ▸ h
    obtain ⟨Q, hQ, -⟩ := markedMapPullback_exists (Over.mk (𝟙 (Spec (.of ℂ)))) n
    obtain ⟨hQ1, hQ2, -⟩ := hQ a X
    exact ⟨⟨_, hG⟩, Q a X, hQ1, hQ2⟩
  let St := fun (n : ℕ) (T : Over (Spec (.of ℂ))) =>
    ((degreeStableMapProperty Y n 0).prop ⟨op T⟩).FullSubcategory
  let cur := fun (n : ℕ) (T : Over (Spec (.of ℂ))) (G : St n T) =>
    (show MarkedMapObject (𝟙 (Spec (.of ℂ))) T.hom n from G.obj).of.obj.curve
  have nat : ∀ (T S : Over (Spec (.of ℂ))) (a : T ⟶ S) (F' : St (r+1) T) (F : St (r+1) S)
      (h : (cur (r+1) T F').total ⟶ (cur (r+1) S F).total),
      IsPullback h (cur (r+1) T F').toBase (cur (r+1) S F).toBase a.left →
      (∀ i, (cur (r+1) T F').marking i ≫ h = a.left ≫ (cur (r+1) S F).marking i) →
      let Q' := cur r T ((Φ T).obj F').right
      let Q := cur r S ((Φ S).obj F).right
      ∃ k : Q'.total ⟶ Q.total,
        IsPullback k Q'.toBase Q.toBase a.left ∧
          (∀ i, Q'.marking i ≫ k = a.left ≫ Q.marking i) ∧
          ((Φ T).obj F').hom.left ≫ k = a.left ≫ ((Φ S).obj F).hom.left :=
    (fun T S a F' F h hh hhm => by
      obtain ⟨PS, PT, PD, hPS, hPT, hPD, χ, hsec, -⟩ := hbase S T a
      let X : MarkedMapObject (𝟙 (Spec (.of ℂ))) S.hom (r + 1) := F.obj
      let X' : MarkedMapObject (𝟙 (Spec (.of ℂ))) T.hom (r + 1) := F'.obj
      -- `F'` is the pullback of `F`
      obtain ⟨Q, hQ, -⟩ := markedMapPullback_exists (Over.mk (𝟙 (Spec (.of ℂ)))) (r + 1)
      obtain ⟨hQ1, hQ2, -⟩ := hQ a X
      obtain ⟨e, -⟩ := markedMapPoint_exists_iso_pull (r + 1) a X' X (Q a X) hQ1 hQ2 h hh hhm
      have hFS : (PS.obj F).obj = (markedMapPull (𝟙 (Spec (.of ℂ))) (r + 1) a).obj X :=
        Functor.congr_obj hPS F
      have e₁ : F' ≅ PS.obj F := ObjectProperty.isoMk _ (e ≪≫ eqToIso hFS.symm)
      have g : (Φ T).obj F' ≅ PD.obj ((Φ S).obj F) := (Φ T).mapIso e₁ ≪≫ χ.app F
      let D := (Φ S).obj F
      have hD₁ : (PD.obj D).right = PT.obj D.right := Functor.congr_obj hPD D
      let V : MarkedMapObject (𝟙 (Spec (.of ℂ))) S.hom r := D.right.obj
      let V' : MarkedMapObject (𝟙 (Spec (.of ℂ))) T.hom r := (PD.obj D).right.obj
      have hD : V' = (markedMapPull (𝟙 (Spec (.of ℂ))) r a).obj V := by
        change (PD.obj D).right.obj = _
        rw [hD₁]
        exact Functor.congr_obj hPT D.right
      obtain ⟨hp1, hp2⟩ := markedMapPull_isPullback_fst (𝟙 (Spec (.of ℂ))) r a V V' hD
      let gr := (StructuredArrow.proj _ _).mapIso g
      let eg : (show MarkedMapObject (𝟙 (Spec (.of ℂ))) T.hom r from
          ((Φ T).obj F').right.obj) ≅ V' :=
        ⟨gr.hom.hom, gr.inv.hom, congrArg (fun f => f.hom) gr.hom_inv_id,
          congrArg (fun f => f.hom) gr.inv_hom_id⟩
      obtain ⟨hg1, hg2⟩ := markedMapPoint_isPullback_of_iso (𝟙 (Spec (.of ℂ))) T.hom r eg
      refine ⟨eg.hom.iso.hom.hom.curve.hom ≫
        (eqToHom (congrArg (fun W : MarkedMapObject (𝟙 (Spec (.of ℂ))) T.hom r =>
            W.of.obj.curve.total) hD) ≫
          pullback.fst V.of.obj.curve.toBase a.left), ?_, fun i => ?_, ?_⟩
      · have h' := hg1.paste_horiz hp1
        rw [Category.id_comp] at h'
        exact h'
      · rw [← Category.assoc, hg2]
        exact hp2 i
      · have hw : ((Φ T).obj F').hom.left ≫ eg.hom.iso.hom.hom.curve.hom =
            (PD.obj D).hom.left :=
          congrArg CommaMorphism.left (StructuredArrow.w g.hom)
        have hs := hsec D
        beta_reduce at hs
        refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hw)).trans ?_
        exact (congrArg ((PD.obj D).hom.left ≫ ·) (eqToHom_trans_assoc _ _ _).symm).trans hs)
  have step := stableMarkedCurve_section_step (B := Spec (.of ℂ)) (r := r)
    (fun T => ((degreeStableMapProperty Y r 0).prop ⟨op T⟩).FullSubcategory)
    (fun T G => (show MarkedMapObject (𝟙 (Spec (.of ℂ))) T.hom r from G.obj).of.obj.curve)
    (fun T => ((degreeStableMapProperty Y (r + 1) 0).prop ⟨op T⟩).FullSubcategory)
    (fun T G => (show MarkedMapObject (𝟙 (Spec (.of ℂ))) T.hom (r + 1) from G.obj).of.obj.curve)
    M M' U₀ F₀
    (fun T G => universalStableMarkedCurve_exists_cartesian U T G.obj (hst r T G))
    (fun T G α β k l hk hkm hl hlm =>
      universalStableMarkedCurve_unique_cartesian U T G.obj (hst r T G) α β k l hk hkm hl hlm)
    (fun T F => by
      let X : MarkedMapObject (𝟙 (Spec (.of ℂ))) T.hom (r + 1) := F.obj
      let Z : MarkedMapObject (𝟙 (Spec (.of ℂ))) T.hom (r + 1) :=
        ⟨⟨X.of.obj.reindex σ.symm.toEmbedding, X.of.property⟩⟩
      have hZ : PrestableMap.IsStableMap Z.of.obj :=
        isStableMap_reindex_perm _ σ.symm (hst (r + 1) T F)
      obtain ⟨α, k, hk, hkm⟩ := universalStableMarkedCurve_exists_cartesian U' T Z hZ
      refine ⟨α, k, hk, fun i => ?_⟩
      have h := hkm (σ i)
      change X.of.obj.curve.marking (σ.symm (σ i)) ≫ k = _ at h
      rw [Equiv.symm_apply_apply] at h
      exact h)
    (fun T F α β k l hk hkm hl hlm => by
      let X : MarkedMapObject (𝟙 (Spec (.of ℂ))) T.hom (r + 1) := F.obj
      let Z : MarkedMapObject (𝟙 (Spec (.of ℂ))) T.hom (r + 1) :=
        ⟨⟨X.of.obj.reindex σ.symm.toEmbedding, X.of.property⟩⟩
      have hZ : PrestableMap.IsStableMap Z.of.obj :=
        isStableMap_reindex_perm _ σ.symm (hst (r + 1) T F)
      have key : ∀ (γ : T ⟶ M') (m : X.of.obj.curve.total ⟶ U'.family.obj.of.obj.curve.total),
          (∀ i, X.of.obj.curve.marking i ≫ m =
            γ.left ≫ U'.family.obj.of.obj.curve.marking (σ i)) →
          ∀ j, Z.of.obj.curve.marking j ≫ m = γ.left ≫ U'.family.obj.of.obj.curve.marking j := by
        intro γ m hm j
        have h := hm (σ.symm j)
        rw [Equiv.apply_symm_apply] at h
        exact h
      exact (universalStableMarkedCurve_unique_cartesian U' T Z hZ α β k l hk (key α k hkm)
        hl (key β l hlm)).1)
    (fun T F => ((Φ T).obj F).right)
    (fun T F => ((Φ T).obj F).hom.left)
    (fun T F => Over.w ((Φ T).obj F).hom)
    (fun T S a G => hpull r T S a G)
    (fun T S a F => hpull (r + 1) T S a F)
    nat
    (fun T G s hs => by
      have := heq T
      let D : StructuredArrow (Over.mk (𝟙 T.left))
          (ObjectProperty.ι _ ⋙ Core.inclusion _ ⋙ ObjectProperty.ι _ ⋙
            PrestableMap.toCurve ⋙ PointedPrestableFamily.toOver) :=
        StructuredArrow.mk (Y := G) (Over.homMk s hs)
      let F := (Φ T).objPreimage D
      let g : (Φ T).obj F ≅ D := (Φ T).objObjPreimageIso D
      let gr := (StructuredArrow.proj _ _).mapIso g
      let eg : (show MarkedMapObject (𝟙 (Spec (.of ℂ))) T.hom r from
          ((Φ T).obj F).right.obj) ≅
          (show MarkedMapObject (𝟙 (Spec (.of ℂ))) T.hom r from G.obj) :=
        ⟨gr.hom.hom, gr.inv.hom, congrArg (fun f => f.hom) gr.hom_inv_id,
          congrArg (fun f => f.hom) gr.inv_hom_id⟩
      obtain ⟨hg1, hg2⟩ := markedMapPoint_isPullback_of_iso (𝟙 (Spec (.of ℂ))) T.hom r eg
      refine ⟨F, eg.hom.iso.hom.hom.curve.hom, hg1, hg2, ?_⟩
      exact congrArg CommaMorphism.left (StructuredArrow.w g.hom))
    (fun T F F' k hk hkm hks => by
      have := heq T
      obtain ⟨e, he⟩ := markedMapPoint_exists_iso_of_isPullback T.hom r
        (show MarkedMapObject (𝟙 (Spec (.of ℂ))) T.hom r from ((Φ T).obj F).right.obj)
        (show MarkedMapObject (𝟙 (Spec (.of ℂ))) T.hom r from ((Φ T).obj F').right.obj)
        k hk hkm
      have g : (Φ T).obj F ≅ (Φ T).obj F' :=
        StructuredArrow.isoMk (ObjectProperty.isoMk _ e) (by
          apply Over.OverMorphism.ext
          change ((Φ T).obj F).hom.left ≫ e.hom.iso.hom.hom.curve.hom = ((Φ T).obj F').hom.left
          rw [he]
          exact hks)
      let gr := (Φ T).preimageIso g
      let eg : (show MarkedMapObject (𝟙 (Spec (.of ℂ))) T.hom (r + 1) from F.obj) ≅
          (show MarkedMapObject (𝟙 (Spec (.of ℂ))) T.hom (r + 1) from F'.obj) :=
        ⟨gr.hom.hom, gr.inv.hom, congrArg (fun f => f.hom) gr.hom_inv_id,
          congrArg (fun f => f.hom) gr.inv_hom_id⟩
      obtain ⟨hg1, hg2⟩ := markedMapPoint_isPullback_of_iso (𝟙 (Spec (.of ℂ))) T.hom (r + 1) eg
      exact ⟨eg.hom.iso.hom.hom.curve.hom, hg1, hg2⟩)
  obtain ⟨b, k, hk, he, hkm⟩ := step
  let G := ((Φ M').obj F₀).right
  let W : (stableMapSlicePseudofunctor (𝟙 (Spec (.of ℂ))) r).obj ⟨op M'⟩ :=
    ⟨G.obj, stableMapObjectProperty_prop_iff.mpr (hst r M' G)⟩
  have model (T : Over (Spec (.of ℂ))) (F : St (r+1) T) :
      extraMarkFiberDescription (Nat.succ_pos r)
        (PrestableMap.const (q := 𝟙 T.left) (cur (r+1) T F) (𝟙 _) (by simp))
        (PrestableMap.const (q := 𝟙 T.left) (cur r T ((Φ T).obj F).right) (𝟙 _) (by simp))
        (Iso.refl _) ((ρ T).app F).left (Over.w ((ρ T).app F))
        ((Φ T).obj F).hom.left (Over.w ((Φ T).obj F).hom) := by
    obtain ⟨-, hm, h0, hx⟩ := hprop T F
    refine (extraMarkFiberDescription_iff _ _ _ _ _ _ _ _).mpr
      ⟨Category.id_comp _, ?_, h0.symm, hm, ?_⟩
    · change ((ρ T).app F).left ≫ ((cur r T ((Φ T).obj F).right).toBase ≫ 𝟙 _) ≫ 𝟙 _ =
        (cur (r+1) T F).toBase ≫ 𝟙 _
      erw [Category.comp_id, Category.comp_id, Category.comp_id]
      exact Over.w ((ρ T).app F)
    · intro K _ _ t
      refine extraMarkGeometric_upgrade ?_ ?_ (hx K t)
      · exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)
      · exact pullback.lift_snd _ _ _
  refine ⟨b, W, ((ρ M').app F₀).left, Over.w ((ρ M').app F₀),
    ((Φ M').obj F₀).hom.left, Over.w ((Φ M').obj F₀).hom, k, hk, he, hkm,
    model M' F₀, ?_⟩
  intro T a
  obtain ⟨F,l,hl,hlm⟩ := hpull (r+1) T M' a F₀
  obtain ⟨v,hv,hvm,hvs⟩ := nat T M' a F F₀ l hl hlm
  refine ⟨cur (r+1) T F, cur r T ((Φ T).obj F).right, l, v ≫ k, ((ρ T).app F).left,
    Over.w ((ρ T).app F), ((Φ T).obj F).hom.left, Over.w ((Φ T).obj F).hom,
    F.obj.of.property, ((Φ T).obj F).right.obj.of.property, hl, hlm, ?_, ?_, ?_, model T F⟩
  · rw [Category.assoc]
    exact hv.paste_horiz hk
  · intro i
    erw [← Category.assoc, hvm, Category.assoc, hkm, Category.assoc, Category.assoc, Category.assoc]
  · erw [← Category.assoc, hvs, Category.assoc, he]

end HodgeAtoms.Stack
