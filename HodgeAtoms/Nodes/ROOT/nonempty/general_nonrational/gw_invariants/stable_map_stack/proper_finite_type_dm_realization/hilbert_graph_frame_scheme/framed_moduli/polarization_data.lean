module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stable_map_polarization_data
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization
public import HodgeAtoms.Nodes.def.concept.stable_map_polarization.data_leaf1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.stableMapPolarizationPullbackIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.pushforward_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_cohomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_cohomology.polarization_total_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_cohomology.stable_map_polarization_dualizing_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_cohomology.stable_map_polarization_marking_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.ideal_regularity.fiber_rank_and_very_ampleness.very_ample_iso
import HodgeAtoms.Nodes.def.stack_layer.is_stable_map.postcomp_iff
import HodgeAtoms.Nodes.def.stack_layer.genus_zero.pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_cohomology.stable_map_polarization_euler_degree_tensor_add
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.stableMapPolarizationPullbackIso.api
import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import StacksFrontier.AlgebraicGeometry.Perfect.SingleDegreeRankOpenInt
import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Free

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms.HilbertGraph

local notation "Base" => Spec (CommRingCat.of ℂ)

/-- The genus-zero stable-map polarization system for maps into a smooth projective complex
variety, with polarization sheaf the concrete `stableMapPolarization` and log dualizing sheaf
its dualizing-times-marking-divisor factor. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.polarization_data"]
def hilbertGraphPolarizationData (Y : SmoothProjectiveComplexVariety) (N : ℕ)
    (j : Y.over ⟶ (standardProjectiveO1 N).1) [IsClosedImmersion j.left]
    (n d : ℕ) (hd : 3 ≤ 3 * d + n)
    (hH : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Base),
      letI : (pullback Y.over.hom s).Over (Spec (.of K)) := ⟨pullback.snd Y.over.hom s⟩
      IsVeryAmple K (pullback Y.over.hom s)
        ((InvertibleSheaf.pullback (pullback.fst Y.over.hom s)).obj
          ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2))) :
    StableMapPolarizationData Y.over
      ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2) hH n d hd where
  logDualizing S ξ :=
    let π := ξ.of.obj.curve.toBase
    let ω := (schemeNodalDualizingDescent (𝟙 S.left) π π (Category.comp_id π)).1
    let I := ξ.of.obj.curve.isRelativeEffectiveCartier_prod_ker_marking.isEffectiveCartier.toInvertibleSheaf
    InvertibleSheaf.tensorProduct ω (InvertibleSheaf.dual I)
  sheaf S ξ :=
    stableMapPolarization ξ.of.obj.curve
      (ξ.of.obj.map ≫ pullback.fst Y.over.hom S.hom)
      ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2)
  sheafIso S ξ := Iso.refl _
  fiber_veryAmple_and_degree S ξ hstable hdeg K _ _ s := by
    let π := ξ.of.obj.curve.toBase
    let f := ξ.of.obj.map ≫ pullback.fst Y.over.hom S.hom
    let H := (InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2
    let p := pullback.fst π s
    let ξs := ξ.of.obj.pullback s
    have hgen0 : Stack.GenusZero π := ξ.of.property
    have hgenus : Stack.GenusZero ξs.curve.toBase :=
      Stack.GenusZero.of_isPullback (IsPullback.of_hasPullback π s) hgen0
    letI : (pullback π s).Over (Spec (.of K)) := ⟨pullback.snd π s⟩
    have hfseq : ξs.map ≫ (pullback.fst (pullback.snd Y.over.hom S.hom) s ≫
        pullback.fst Y.over.hom S.hom) = p ≫ f :=
      (PrestableMap.pullback_map_fst_assoc ξ.of.obj s _).trans (Category.assoc _ _ _)
    let Ys := pullback Y.over.hom (s ≫ S.hom)
    letI : Ys.Over (Spec (.of K)) := ⟨pullback.snd Y.over.hom (s ≫ S.hom)⟩
    let Hs : InvertibleSheaf Ys :=
      (InvertibleSheaf.pullback (pullback.fst Y.over.hom (s ≫ S.hom))).obj H
    have hHs : IsVeryAmple K Ys Hs := hH K (s ≫ S.hom)
    let sqp : IsPullback (pullback.fst (pullback.snd Y.over.hom S.hom) s ≫
        pullback.fst Y.over.hom S.hom) (pullback.snd (pullback.snd Y.over.hom S.hom) s)
        Y.over.hom (s ≫ S.hom) :=
      (IsPullback.of_hasPullback _ s).paste_horiz (IsPullback.of_hasPullback Y.over.hom S.hom)
    have hf'fst2 : ξs.map ≫ sqp.isoPullback.hom ≫ pullback.fst Y.over.hom (s ≫ S.hom) =
        ξs.map ≫ (pullback.fst (pullback.snd Y.over.hom S.hom) s ≫
          pullback.fst Y.over.hom S.hom) := by
      rw [sqp.isoPullback_hom_fst]
    have hf'fst : ξs.map ≫ sqp.isoPullback.hom ≫ pullback.fst Y.over.hom (s ≫ S.hom) =
        p ≫ f := hf'fst2.trans hfseq
    have hf' : ξs.map ≫ sqp.isoPullback.hom ≫ (Ys ↘ Spec (.of K)) =
        ξs.curve.toBase := by
      show ξs.map ≫ sqp.isoPullback.hom ≫ pullback.snd Y.over.hom (s ≫ S.hom) = _
      rw [sqp.isoPullback_hom_snd]
      exact ξs.w
    have hdegree : PrestableMap.degree K
        ⟨ξs.curve, ξs.map ≫ sqp.isoPullback.hom, hf'⟩ (LineBundleClass.mk Hs) = (d : ℤ) := by
      rw [PrestableMap.degree_def, LineBundleClass.pullback_mk, LineBundleClass.eulerDegree_mk]
      have hiso : ((InvertibleSheaf.pullback (ξs.map ≫ sqp.isoPullback.hom)).obj Hs).obj ≅
          ((InvertibleSheaf.pullback (p ≫ f)).obj H).obj :=
        (Scheme.Modules.pullbackComp _ _).app H.obj ≪≫
          (Scheme.Modules.pullbackCongr ((Category.assoc _ _ _).trans hf'fst)).app H.obj
      rw [InvertibleSheaf.eulerDegree_congr K hiso]
      exact hdeg K s
    have hstable' : PrestableMap.IsStableMap
        ⟨ξs.curve, ξs.map ≫ sqp.isoPullback.hom, hf'⟩ := by
      have hh : sqp.isoPullback.hom ≫ (Ys ↘ Spec (.of K)) =
          pullback.snd (pullback.snd Y.over.hom S.hom) s := by
        show sqp.isoPullback.hom ≫ pullback.snd Y.over.hom (s ≫ S.hom) = _
        exact sqp.isoPullback_hom_snd
      exact (HodgeAtoms.isStableMap_postcomp_iff ξs sqp.isoPullback.hom hh).mpr
        (hstable.pullback s)
    have hCoh := fiberCohomology n d (3 * d + n - 2) ξs.curve
      (ξs.map ≫ sqp.isoPullback.hom) hf' Hs hHs hdegree (by omega) (by omega) hgenus hstable'
    have e1 : (InvertibleSheaf.pullback p).obj (stableMapPolarization ξ.of.obj.curve f H) ≅
        stableMapPolarization ξs.curve
          (ξs.map ≫ (pullback.fst (pullback.snd Y.over.hom S.hom) s ≫
            pullback.fst Y.over.hom S.hom)) H :=
      stableMapPolarizationPullbackIso ξ.of.obj.curve ξs.curve
        (IsPullback.of_hasPullback π s)
        (fun idx => PointedPrestableFamily.pullback_marking_fst ξ.of.obj.curve s idx)
        hfseq.symm H
    have e2 : stableMapPolarization ξs.curve
          (ξs.map ≫ (pullback.fst (pullback.snd Y.over.hom S.hom) s ≫
            pullback.fst Y.over.hom S.hom)) H ≅
        stableMapPolarization ξs.curve (ξs.map ≫ sqp.isoPullback.hom) Hs := by
      dsimp only [stableMapPolarization]
      refine InvertibleSheaf.tensorProductCongrRight ?_
      let H3 := InvertibleSheaf.tensorProduct (InvertibleSheaf.tensorProduct H H) H
      let fstYs := pullback.fst Y.over.hom (s ≫ S.hom)
      have hH3 : InvertibleSheaf.tensorProduct (InvertibleSheaf.tensorProduct Hs Hs) Hs ≅
          (InvertibleSheaf.pullback fstYs).obj H3 :=
        (InvertibleSheaf.tensorProductCongrLeft
          (InvertibleSheaf.pullbackTensorProductIso fstYs H H).symm) ≪≫
          (InvertibleSheaf.pullbackTensorProductIso fstYs
            (InvertibleSheaf.tensorProduct H H) H).symm
      let ePull : ((InvertibleSheaf.pullback (ξs.map ≫ sqp.isoPullback.hom)).obj
            ((InvertibleSheaf.pullback fstYs).obj H3)).obj ≅
          ((InvertibleSheaf.pullback
            (ξs.map ≫ (pullback.fst (pullback.snd Y.over.hom S.hom) s ≫
              pullback.fst Y.over.hom S.hom))).obj H3).obj :=
        (Scheme.Modules.pullbackComp _ _).app H3.obj ≪≫
          (Scheme.Modules.pullbackCongr ((Category.assoc _ _ _).trans hf'fst2)).app H3.obj
      let ePullInv : (InvertibleSheaf.pullback (ξs.map ≫ sqp.isoPullback.hom)).obj
            ((InvertibleSheaf.pullback fstYs).obj H3) ≅
          (InvertibleSheaf.pullback
            (ξs.map ≫ (pullback.fst (pullback.snd Y.over.hom S.hom) s ≫
              pullback.fst Y.over.hom S.hom))).obj H3 :=
        { hom := ObjectProperty.homMk ePull.hom
          inv := ObjectProperty.homMk ePull.inv
          hom_inv_id := by apply ObjectProperty.hom_ext; exact ePull.hom_inv_id
          inv_hom_id := by apply ObjectProperty.hom_ext; exact ePull.inv_hom_id }
      exact ePullInv.symm ≪≫
        ((InvertibleSheaf.pullback (ξs.map ≫ sqp.isoPullback.hom)).mapIso hH3).symm
    let ePol : stableMapPolarization ξs.curve (ξs.map ≫ sqp.isoPullback.hom) Hs ≅
        (InvertibleSheaf.pullback p).obj (stableMapPolarization ξ.of.obj.curve f H) :=
      e2.symm ≪≫ e1.symm
    -- degrees of the two factors of the log dualizing sheaf
    have hωdeg : InvertibleSheaf.eulerDegree K
        ((InvertibleSheaf.pullback p).obj
          ((schemeNodalDualizingDescent (𝟙 S.left) π π (Category.comp_id π)).1)) = -2 := by
      have eω := schemeNodalDualizingLineBaseChangeIso ξ.of.obj.curve.prestableFamily
        (IsPullback.of_hasPullback π s)
      have eωinv : (InvertibleSheaf.pullback p).obj
            ((schemeNodalDualizingDescent (𝟙 S.left) π π (Category.comp_id π)).1) ≅
          (schemeNodalDualizingDescent (𝟙 (Spec (.of K))) ξs.curve.toBase ξs.curve.toBase
            (Category.comp_id ξs.curve.toBase)).1 :=
        ObjectProperty.isoMk _ eω
      rw [InvertibleSheaf.eulerDegree_congr
        (L := (InvertibleSheaf.pullback p).obj
          ((schemeNodalDualizingDescent (𝟙 S.left) π π (Category.comp_id π)).1))
        (M := (schemeNodalDualizingDescent (𝟙 (Spec (.of K))) ξs.curve.toBase ξs.curve.toBase
          (Category.comp_id ξs.curve.toBase)).1) K
        ((ObjectProperty.ι _).mapIso eωinv)]
      exact stableMapPolarization_dualizingDegree K n ξs.curve hgenus
    have hDdeg : InvertibleSheaf.eulerDegree K
        ((InvertibleSheaf.pullback p).obj
          (InvertibleSheaf.dual
            ξ.of.obj.curve.isRelativeEffectiveCartier_prod_ker_marking.isEffectiveCartier.toInvertibleSheaf)) =
        (n : ℤ) := by
      have hI : (∏ i, (ξ.of.obj.curve.marking i).ker).comap p =
          ∏ i, (ξs.curve.marking i).ker := by
        rw [Scheme.IdealSheafData.comap_prod]
        refine Finset.prod_congr rfl fun i _ => ?_
        apply (Scheme.IdealSheafData.ker_eq_comap_of_isPullback (g := s)
          (ξ.of.obj.curve.marking i) ?_).symm
        refine IsPullback.of_right ?_
          (PointedPrestableFamily.pullback_marking_fst ξ.of.obj.curve s i)
          (IsPullback.of_hasPullback π s).flip
        have h1 : ξs.curve.marking i ≫ pullback.snd π s = 𝟙 (Spec (.of K)) :=
          ξs.curve.marking_comp_toBase i
        have h2 : ξ.of.obj.curve.marking i ≫ π = 𝟙 S.left :=
          ξ.of.obj.curve.marking_comp_toBase i
        show IsPullback (ξs.curve.marking i ≫ pullback.snd π s) s s
          (ξ.of.obj.curve.marking i ≫ π)
        rw [h1, h2]
        exact IsPullback.id_horiz s
      have hCartier : (∏ i, (ξ.of.obj.curve.marking i).ker).IsEffectiveCartier :=
        ξ.of.obj.curve.isRelativeEffectiveCartier_prod_ker_marking.isEffectiveCartier
      have hCartier' : (∏ i, (ξs.curve.marking i).ker).IsEffectiveCartier :=
        ξs.curve.isRelativeEffectiveCartier_prod_ker_marking.isEffectiveCartier
      haveI : IsIso ((∏ i, (ξ.of.obj.curve.marking i).ker).pullbackSheafHom p) :=
        Scheme.IdealSheafData.isIso_pullbackSheafHom _ p hCartier (hI.symm ▸ hCartier')
      let idealIso : (Scheme.Modules.pullback p).obj
            (∏ i, (ξ.of.obj.curve.marking i).ker).sheaf ≅
          (∏ i, (ξs.curve.marking i).ker).sheaf :=
        asIso ((∏ i, (ξ.of.obj.curve.marking i).ker).pullbackSheafHom p) ≪≫
          eqToIso (congrArg Scheme.IdealSheafData.sheaf hI)
      have eInv : ((InvertibleSheaf.pullback p).obj
            hCartier.toInvertibleSheaf).obj ≅ hCartier'.toInvertibleSheaf.obj :=
        eqToIso (InvertibleSheaf.pullback_obj_obj p _) ≪≫
          eqToIso (congrArg (Scheme.Modules.pullback p).obj hCartier.toInvertibleSheaf_obj) ≪≫
          idealIso ≪≫ eqToIso hCartier'.toInvertibleSheaf_obj.symm
      have eDmod : ((InvertibleSheaf.pullback p).obj
            (InvertibleSheaf.dual hCartier.toInvertibleSheaf)).obj ≅
          (InvertibleSheaf.dual hCartier'.toInvertibleSheaf).obj :=
        (ObjectProperty.ι _).mapIso (InvertibleSheaf.pullbackDualIso p _) ≪≫
          eqToIso (InvertibleSheaf.dual_obj _) ≪≫ SheafOfModules.dualIso eInv ≪≫
          eqToIso (InvertibleSheaf.dual_obj _).symm
      rw [InvertibleSheaf.eulerDegree_congr K eDmod]
      exact stableMapPolarization_markingDegree K n ξs.curve
    refine ⟨?_, ?_, ?_⟩
    · show InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback p).obj
          (InvertibleSheaf.tensorProduct
            ((schemeNodalDualizingDescent (𝟙 S.left) π π (Category.comp_id π)).1)
            (InvertibleSheaf.dual
              ξ.of.obj.curve.isRelativeEffectiveCartier_prod_ker_marking.isEffectiveCartier.toInvertibleSheaf))) =
        (n : ℤ) - 2
      rw [InvertibleSheaf.eulerDegree_congr K
        ((ObjectProperty.ι _).mapIso (InvertibleSheaf.pullbackTensorProductIso p _ _))]
      have hsum : InvertibleSheaf.eulerDegree K
          (InvertibleSheaf.tensorProduct
            ((InvertibleSheaf.pullback p).obj
              ((schemeNodalDualizingDescent (𝟙 S.left) π π (Category.comp_id π)).1))
            ((InvertibleSheaf.pullback p).obj
              (InvertibleSheaf.dual
                ξ.of.obj.curve.isRelativeEffectiveCartier_prod_ker_marking.isEffectiveCartier.toInvertibleSheaf))) =
          InvertibleSheaf.eulerDegree K
            ((InvertibleSheaf.pullback p).obj
              ((schemeNodalDualizingDescent (𝟙 S.left) π π (Category.comp_id π)).1)) +
          InvertibleSheaf.eulerDegree K
            ((InvertibleSheaf.pullback p).obj
              (InvertibleSheaf.dual
                ξ.of.obj.curve.isRelativeEffectiveCartier_prod_ker_marking.isEffectiveCartier.toInvertibleSheaf)) :=
        stableMapPolarization_eulerDegree_tensorAdd K n ξs.curve _ _
      rw [hsum, hωdeg, hDdeg]
      ring
    · show IsVeryAmple K (pullback π s)
          ((InvertibleSheaf.pullback p).obj (stableMapPolarization ξ.of.obj.curve f H))
      exact HodgeAtoms.isVeryAmple_of_iso _ _ ePol rfl hCoh.2.2
    · show InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback p).obj
          (stableMapPolarization ξ.of.obj.curve f H)) = ((3 * d + n - 2 : ℕ) : ℤ)
      rw [InvertibleSheaf.eulerDegree_congr
        (L := (InvertibleSheaf.pullback p).obj (stableMapPolarization ξ.of.obj.curve f H))
        (M := stableMapPolarization ξs.curve (ξs.map ≫ sqp.isoPullback.hom) Hs) K
        ((ObjectProperty.ι _).mapIso ePol.symm)]
      exact stableMapPolarization_eulerDegree_eq n d (3 * d + n - 2) ξs.curve _ hf' Hs
        hdegree (by omega) hgenus
  pullbackIso a y x u hpb hmark hf :=
    stableMapPolarizationPullbackIso x.of.obj.curve y.of.obj.curve hpb hmark hf _
  pullbackIso_id S y hpb hmark hf := by
    show stableMapPolarizationPullbackIso y.of.obj.curve y.of.obj.curve hpb hmark hf
          ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2) =
        (InvertibleSheaf.pullbackId y.of.obj.curve.total).app
          (stableMapPolarization y.of.obj.curve
            (y.of.obj.map ≫ pullback.fst Y.over.hom S.hom)
            ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2))
    have hcomp := stableMapPolarizationPullbackIso_comp y.of.obj.curve y.of.obj.curve
      y.of.obj.curve (f := y.of.obj.map ≫ pullback.fst Y.over.hom S.hom)
      (f' := y.of.obj.map ≫ pullback.fst Y.over.hom S.hom)
      (f'' := y.of.obj.map ≫ pullback.fst Y.over.hom S.hom)
      (IsPullback.id_horiz _) (fun i => by simp) (Category.id_comp _)
      (IsPullback.id_horiz _) (fun i => by simp) (Category.id_comp _)
      ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2)
    have hα := congrArg Iso.hom hcomp
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom] at hα
    have hT : (stableMapPolarizationPullbackIso y.of.obj.curve y.of.obj.curve
          ((IsPullback.id_horiz _).paste_horiz (IsPullback.id_horiz _))
          (fun i => by simp) (by simp)
          ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2)).hom =
        eqToHom (congrArg (fun k => (InvertibleSheaf.pullback k).obj (stableMapPolarization y.of.obj.curve
            (y.of.obj.map ≫ pullback.fst Y.over.hom S.hom)
            ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2))) (Category.id_comp _)) ≫
          (stableMapPolarizationPullbackIso y.of.obj.curve y.of.obj.curve
          (IsPullback.id_horiz _) (fun i => by simp) (Category.id_comp _)
          ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2)).hom := rfl
    have hα' := hT.symm.trans hα
    set pol := (stableMapPolarization y.of.obj.curve
            (y.of.obj.map ≫ pullback.fst Y.over.hom S.hom)
            ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2)) with hpol
    set E1 := (stableMapPolarizationPullbackIso y.of.obj.curve y.of.obj.curve
          (IsPullback.id_horiz _) (fun i => by simp) (Category.id_comp _)
          ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2)) with hE1
    have hβ := InvertibleSheaf.pullbackComp_id_comp (𝟙 y.of.obj.curve.total) pol
    have hγ := InvertibleSheaf.pullbackComp_comp_id (𝟙 y.of.obj.curve.total) pol
    have step1 : ((InvertibleSheaf.pullbackComp (𝟙 _) (𝟙 _)).inv.app pol ≫
          (InvertibleSheaf.pullbackId _).hom.app ((InvertibleSheaf.pullback (𝟙 _)).obj pol)) ≫
          E1.hom =
        (InvertibleSheaf.pullbackComp (𝟙 _) (𝟙 _)).inv.app pol ≫
          (InvertibleSheaf.pullback (𝟙 _)).map E1.hom ≫ E1.hom := by
      calc ((InvertibleSheaf.pullbackComp (𝟙 _) (𝟙 _)).inv.app pol ≫
            (InvertibleSheaf.pullbackId _).hom.app ((InvertibleSheaf.pullback (𝟙 _)).obj pol)) ≫
            E1.hom
          = eqToHom (congrArg (fun k => (InvertibleSheaf.pullback k).obj pol)
              (Category.id_comp _)) ≫ E1.hom := by rw [hβ]
        _ = (InvertibleSheaf.pullbackComp (𝟙 _) (𝟙 _)).inv.app pol ≫
              (InvertibleSheaf.pullback (𝟙 _)).map E1.hom ≫ E1.hom := hα'
    have step2 : ((InvertibleSheaf.pullbackComp (𝟙 _) (𝟙 _)).inv.app pol ≫
          (InvertibleSheaf.pullback (𝟙 _)).map ((InvertibleSheaf.pullbackId _).hom.app pol)) ≫
          E1.hom =
        (InvertibleSheaf.pullbackComp (𝟙 _) (𝟙 _)).inv.app pol ≫
          (InvertibleSheaf.pullback (𝟙 _)).map E1.hom ≫ E1.hom := by
      calc ((InvertibleSheaf.pullbackComp (𝟙 _) (𝟙 _)).inv.app pol ≫
            (InvertibleSheaf.pullback (𝟙 _)).map ((InvertibleSheaf.pullbackId _).hom.app pol)) ≫
            E1.hom
          = eqToHom (congrArg (fun k => (InvertibleSheaf.pullback k).obj pol)
              (Category.id_comp _)) ≫ E1.hom := by rw [hγ]
        _ = (InvertibleSheaf.pullbackComp (𝟙 _) (𝟙 _)).inv.app pol ≫
              (InvertibleSheaf.pullback (𝟙 _)).map E1.hom ≫ E1.hom := hα'
    simp only [Category.assoc] at step1 step2
    haveI : Epi ((InvertibleSheaf.pullbackComp (𝟙 y.of.obj.curve.total)
        (𝟙 y.of.obj.curve.total)).inv.app pol) := inferInstance
    have hδ : (InvertibleSheaf.pullbackId _).hom.app ((InvertibleSheaf.pullback (𝟙 _)).obj pol) ≫
          E1.hom =
        (InvertibleSheaf.pullback (𝟙 _)).map E1.hom ≫ E1.hom := (cancel_epi _).mp step1
    have hε : (InvertibleSheaf.pullback (𝟙 _)).map ((InvertibleSheaf.pullbackId _).hom.app pol) ≫
          E1.hom =
        (InvertibleSheaf.pullback (𝟙 _)).map E1.hom ≫ E1.hom := (cancel_epi _).mp step2
    haveI : Mono E1.hom := inferInstance
    have hmapeq : (InvertibleSheaf.pullback (𝟙 _)).map ((InvertibleSheaf.pullbackId _).hom.app pol) =
        (InvertibleSheaf.pullback (𝟙 _)).map E1.hom := (cancel_mono E1.hom).mp hε
    have hnatE := (InvertibleSheaf.pullbackId _).hom.naturality E1.hom
    have hnatP := (InvertibleSheaf.pullbackId _).hom.naturality ((InvertibleSheaf.pullbackId _).app pol).hom
    simp only [Functor.id_obj, Functor.id_map] at hnatE hnatP
    have hfin : (InvertibleSheaf.pullbackId _).hom.app ((InvertibleSheaf.pullback (𝟙 _)).obj pol) ≫
          ((InvertibleSheaf.pullbackId _).app pol).hom =
        (InvertibleSheaf.pullbackId _).hom.app ((InvertibleSheaf.pullback (𝟙 _)).obj pol) ≫
          E1.hom := by
      calc (InvertibleSheaf.pullbackId _).hom.app ((InvertibleSheaf.pullback (𝟙 _)).obj pol) ≫
            ((InvertibleSheaf.pullbackId _).app pol).hom
          = (InvertibleSheaf.pullback (𝟙 _)).map ((InvertibleSheaf.pullbackId _).app pol).hom ≫
              ((InvertibleSheaf.pullbackId _).app pol).hom := hnatP.symm
        _ = (InvertibleSheaf.pullback (𝟙 _)).map E1.hom ≫
              ((InvertibleSheaf.pullbackId _).app pol).hom := by rw [Iso.app_hom, hmapeq]
        _ = (InvertibleSheaf.pullbackId _).hom.app ((InvertibleSheaf.pullback (𝟙 _)).obj pol) ≫
              E1.hom := hnatE
    haveI : Epi ((InvertibleSheaf.pullbackId _).hom.app
        ((InvertibleSheaf.pullback (𝟙 _)).obj pol)) := inferInstance
    have hpid : ((InvertibleSheaf.pullbackId _).app pol).hom = E1.hom := (cancel_epi _).mp hfin
    exact Iso.ext hpid.symm

  pullbackIso_comp a₁ a₂ z y x u₁ u₂ hpb1 hmark1 hf1 hpb2 hmark2 hf2 hpb12 hmark12 hf12 :=
    stableMapPolarizationPullbackIso_comp x.of.obj.curve y.of.obj.curve z.of.obj.curve
      hpb2 hmark2 hf2 hpb1 hmark1 hf1 _
  pushforward_locallyFree_rank S ξ hstable hdeg := by
    obtain ⟨⟨hF, hrank⟩, -⟩ := stableMapPolarization_pushforward n d (3 * d + n - 2) Y N j S ξ
      hstable ξ.of.property (fun K _ _ s => hdeg K s) (by omega) (by omega)
    obtain ⟨𝒰, h𝒰⟩ :=
      (AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFree_iff_exists_openCover _).mp hF
    refine ⟨𝒰, fun i => ?_⟩
    obtain ⟨I, hIfin, ⟨eI⟩⟩ := h𝒰 i
    by_cases hx : Nonempty (𝒰.X i)
    · obtain ⟨x⟩ := hx
      haveI := hIfin
      have hcard : Nat.card I = 3 * d + n - 1 := by
        have h1 : FiniteLocallyFreeSheaf.rank (⟨_, hF⟩ : FiniteLocallyFreeSheaf S.left)
            (𝒰.f i x) = (3 * d + n - 2) + 1 :=
          FiniteLocallyFreeSheaf.FixedRank.rank_apply ⟨⟨_, hF⟩, hrank⟩ (𝒰.f i x)
        rw [← FiniteLocallyFreeSheaf.rank_pullback_apply (𝒰.f i) ⟨_, hF⟩ x] at h1
        have h2 : FiniteLocallyFreeSheaf.rank ((FiniteLocallyFreeSheaf.pullback (𝒰.f i)).obj
            (⟨_, hF⟩ : FiniteLocallyFreeSheaf S.left)) x = Nat.card I := by
          have hrankeq := FiniteLocallyFreeSheaf.rank_eq_of_iso
            (E := (FiniteLocallyFreeSheaf.pullback (𝒰.f i)).obj
              (⟨_, hF⟩ : FiniteLocallyFreeSheaf S.left))
            (F := FiniteLocallyFreeSheaf.free (𝒰.X i) I)
            (by rw [FiniteLocallyFreeSheaf.pullback_obj_obj, FiniteLocallyFreeSheaf.free_obj]
                exact eI)
          rw [hrankeq]
          exact FiniteLocallyFreeSheaf.rank_free_apply I x
        omega
      exact ⟨eI ≪≫ SheafOfModules.freeCongr
        ((Finite.equivFinOfCardEq hcard).trans Equiv.ulift.symm)⟩
    · haveI : IsEmpty (𝒰.X i) := ⟨fun x => hx ⟨x⟩⟩
      exact ⟨IsZero.iso (Stacks.AlgebraicGeometry.Scheme.Modules.isZero_of_isEmpty _)
        (Stacks.AlgebraicGeometry.Scheme.Modules.isZero_of_isEmpty _)⟩

/-- The polarization sheaf of `hilbertGraphPolarizationData` is the concrete stable-map
polarization of the marked map. -/
theorem hilbertGraphPolarizationData_sheaf (Y : SmoothProjectiveComplexVariety) (N : ℕ)
    (j : Y.over ⟶ (standardProjectiveO1 N).1) [IsClosedImmersion j.left]
    (n d : ℕ) (hd : 3 ≤ 3 * d + n)
    (hH : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Base),
      letI : (pullback Y.over.hom s).Over (Spec (.of K)) := ⟨pullback.snd Y.over.hom s⟩
      IsVeryAmple K (pullback Y.over.hom s)
        ((InvertibleSheaf.pullback (pullback.fst Y.over.hom s)).obj
          ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2)))
    (T : Over Base) (v : MarkedMapObject Y.over.hom T.hom n) :
    (hilbertGraphPolarizationData Y N j n d hd hH).sheaf T v =
      stableMapPolarization v.of.obj.curve
        (v.of.obj.map ≫ pullback.fst Y.over.hom T.hom)
        ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2) := by
  rfl

end HodgeAtoms.HilbertGraph
