module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.first_mark_slice_contraction.q_slice_components
import StacksFrontier.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.api
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.is_prestack
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import StacksFrontier.AlgebraicGeometry.Spaces.RelativeMorphism

public section

open CategoryTheory Opposite AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Identity coherence for the fixed-base first-mark stabilization functors:
the pasting of the whiskered identity comparisons of the source and target
pseudofunctors is contraction-compatible at the identity, hence equals the
designated comparison `c` at the identity by uniqueness. -/
private theorem firstMarkSliceQSliceId
    (Y : SmoothProjectiveComplexVariety)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (n : ℕ) (hn : 1 ≤ n) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n - 1) β
    let B := Over (Spec (.of ℂ))
    let Mn := (degreeStableMapProperty Y n β).fullsubcategory
    let Mn1 := (degreeStableMapProperty Y (n - 1) β).fullsubcategory
    ∀ (qComponents : ∀ S : B, Mn.obj ⟨op S⟩ ⥤ Mn1.obj ⟨op S⟩)
      (rContraction : ∀ (S : B) (η : Mn.obj ⟨op S⟩),
        η.obj.of.obj.curve.total ⟶ ((qComponents S).obj η).obj.of.obj.curve.total)
      (hData : FirstMarkSliceQSliceFibers Y β n hn qComponents rContraction)
      (c : ∀ (S T : B) (a : T ⟶ S),
        ((Mn.map a.op.toLoc).toFunctor ⋙ qComponents T) ≅
          (qComponents S ⋙ (Mn1.map a.op.toLoc).toFunctor)),
      FirstMarkSliceQSliceBaseChange Y β n hn qComponents rContraction hData c →
      ∀ (a : LocallyDiscrete Bᵒᵖ) (X : Mn.obj a),
        (c a.as.unop a.as.unop (𝟙 a.as.unop)).hom.app X ≫
            (Mn1.mapId a).hom.toNatTrans.app ((qComponents a.as.unop).obj X) =
          (qComponents a.as.unop).map ((Mn.mapId a).hom.toNatTrans.app X) := by
  intro B Mn Mn1 qComponents rContraction hData c hBase a X
  letI := degreeStableMapProperty_isClosed Y n β
  letI := degreeStableMapProperty_isClosed Y (n - 1) β
  have hPeq : (Functor.isoWhiskerRight (Cat.Hom.toNatIso (Mn.mapId a))
      (qComponents a.as.unop) ≪≫
    (Functor.isoWhiskerLeft (qComponents a.as.unop)
      (Cat.Hom.toNatIso (Mn1.mapId a))).symm) =
      c a.as.unop a.as.unop (𝟙 a.as.unop) := by
    apply (hBase.compatible_iff a.as.unop a.as.unop (𝟙 a.as.unop) _).mp
    intro η
    obtain ⟨hbase, -, -⟩ := hData.fiber a.as.unop η
    have hnat := hData.naturality a.as.unop ((Mn.mapId a).hom.toNatTrans.app η)
    have hIcurve : ((Mn.mapId a).hom.toNatTrans.app η).hom.iso.hom.hom.curve.hom =
        Limits.pullback.fst η.obj.of.obj.curve.toBase (𝟙 a.as.unop.left) := by
      have h1 : ((Mn.mapId a).hom.toNatTrans.app η).hom =
          ((markedMapSlicePseudofunctor Y.structureMap n).mapId a).hom.toNatTrans.app
            η.obj := rfl
      rw [h1, markedMapSlicePseudofunctor_mapId_app]
      simp only [markedMapPullId, NatIso.ofComponents_hom_app, Core.isoMk_hom_iso]
      erw [ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom,
        TauCeti.AlgebraicGeometry.PrestableMap.isoMk_hom_curve]
      simp
      rfl
    have hJcurve : ((Mn1.mapId a).hom.toNatTrans.app
          ((qComponents a.as.unop).obj η)).hom.iso.hom.hom.curve.hom =
        Limits.pullback.fst ((qComponents a.as.unop).obj η).obj.of.obj.curve.toBase
          (𝟙 a.as.unop.left) := by
      have h1 : ((Mn1.mapId a).hom.toNatTrans.app
            ((qComponents a.as.unop).obj η)).hom =
          ((markedMapSlicePseudofunctor Y.structureMap (n - 1)).mapId a).hom.toNatTrans.app
            ((qComponents a.as.unop).obj η).obj := rfl
      rw [h1, markedMapSlicePseudofunctor_mapId_app]
      simp only [markedMapPullId, NatIso.ofComponents_hom_app, Core.isoMk_hom_iso]
      erw [ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom,
        TauCeti.AlgebraicGeometry.PrestableMap.isoMk_hom_curve]
      simp
      rfl
    have hPcurve : ((Functor.isoWhiskerRight (Cat.Hom.toNatIso (Mn.mapId a))
          (qComponents a.as.unop) ≪≫
        (Functor.isoWhiskerLeft (qComponents a.as.unop)
          (Cat.Hom.toNatIso (Mn1.mapId a))).symm).hom.app η).hom.iso.hom.hom.curve.hom =
        ((qComponents a.as.unop).map
          ((Mn.mapId a).hom.toNatTrans.app η)).hom.iso.hom.hom.curve.hom ≫
          ((Mn1.mapId a).inv.toNatTrans.app
            ((qComponents a.as.unop).obj η)).hom.iso.hom.hom.curve.hom := by
      have hPapp : (Functor.isoWhiskerRight (Cat.Hom.toNatIso (Mn.mapId a))
            (qComponents a.as.unop) ≪≫
          (Functor.isoWhiskerLeft (qComponents a.as.unop)
            (Cat.Hom.toNatIso (Mn1.mapId a))).symm).hom.app η =
          (qComponents a.as.unop).map ((Mn.mapId a).hom.toNatTrans.app η) ≫
            (Mn1.mapId a).inv.toNatTrans.app ((qComponents a.as.unop).obj η) := rfl
      rw [hPapp]
      exact MarkedMapPrestack.crv_comp _ _
    have hJinv_id : (Mn1.mapId a).inv.toNatTrans.app
          ((qComponents a.as.unop).obj η) ≫
        (Mn1.mapId a).hom.toNatTrans.app ((qComponents a.as.unop).obj η) =
        𝟙 ((qComponents a.as.unop).obj η) := by
      have h := congrArg (fun τ => τ.app ((qComponents a.as.unop).obj η))
        (Cat.Hom.toNatIso (Mn1.mapId a)).inv_hom_id
      simpa using h
    have hJinv_fst : ((Mn1.mapId a).inv.toNatTrans.app
          ((qComponents a.as.unop).obj η)).hom.iso.hom.hom.curve.hom ≫
        Limits.pullback.fst ((qComponents a.as.unop).obj η).obj.of.obj.curve.toBase
          (𝟙 a.as.unop.left) =
        𝟙 ((qComponents a.as.unop).obj η).obj.of.obj.curve.total := by
      have hcompcurve : (((Mn1.mapId a).inv.toNatTrans.app
              ((qComponents a.as.unop).obj η) ≫
            (Mn1.mapId a).hom.toNatTrans.app
              ((qComponents a.as.unop).obj η)).hom.iso.hom.hom.curve.hom) =
          ((Mn1.mapId a).inv.toNatTrans.app
              ((qComponents a.as.unop).obj η)).hom.iso.hom.hom.curve.hom ≫
            ((Mn1.mapId a).hom.toNatTrans.app
              ((qComponents a.as.unop).obj η)).hom.iso.hom.hom.curve.hom :=
        MarkedMapPrestack.crv_comp _ _
      have h2 : ((Mn1.mapId a).inv.toNatTrans.app
              ((qComponents a.as.unop).obj η)).hom.iso.hom.hom.curve.hom ≫
            ((Mn1.mapId a).hom.toNatTrans.app
              ((qComponents a.as.unop).obj η)).hom.iso.hom.hom.curve.hom =
          𝟙 ((qComponents a.as.unop).obj η).obj.of.obj.curve.total :=
        hcompcurve.symm.trans
          (congrArg (fun ψ => ψ.hom.iso.hom.hom.curve.hom) hJinv_id)
      rw [hJcurve] at h2
      exact h2
    have hJinv_snd : ((Mn1.mapId a).inv.toNatTrans.app
          ((qComponents a.as.unop).obj η)).hom.iso.hom.hom.curve.hom ≫
        Limits.pullback.snd ((qComponents a.as.unop).obj η).obj.of.obj.curve.toBase
          (𝟙 a.as.unop.left) =
        ((qComponents a.as.unop).obj η).obj.of.obj.curve.toBase := by
      have hsnd : Limits.pullback.snd
            ((qComponents a.as.unop).obj η).obj.of.obj.curve.toBase
            (𝟙 a.as.unop.left) =
          Limits.pullback.fst ((qComponents a.as.unop).obj η).obj.of.obj.curve.toBase
            (𝟙 a.as.unop.left) ≫
            ((qComponents a.as.unop).obj η).obj.of.obj.curve.toBase :=
        (Category.comp_id _).symm.trans Limits.pullback.condition.symm
      rw [hsnd]
      exact ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ ((qComponents a.as.unop).obj η).obj.of.obj.curve.toBase)
          hJinv_fst)).trans (Category.id_comp _)
    have hnat' : rContraction a.as.unop ((Mn.map (𝟙 a)).toFunctor.obj η) ≫
          ((qComponents a.as.unop).map
            ((Mn.mapId a).hom.toNatTrans.app η)).hom.iso.hom.hom.curve.hom =
        ((Mn.mapId a).hom.toNatTrans.app η).hom.iso.hom.hom.curve.hom ≫
          rContraction a.as.unop η := hnat
    show rContraction a.as.unop ((Mn.map (𝟙 a)).toFunctor.obj η) ≫
        ((Functor.isoWhiskerRight (Cat.Hom.toNatIso (Mn.mapId a))
            (qComponents a.as.unop) ≪≫
          (Functor.isoWhiskerLeft (qComponents a.as.unop)
            (Cat.Hom.toNatIso (Mn1.mapId a))).symm).hom.app η).hom.iso.hom.hom.curve.hom =
      Limits.pullback.map η.obj.of.obj.curve.toBase (𝟙 a.as.unop.left)
        ((qComponents a.as.unop).obj η).obj.of.obj.curve.toBase (𝟙 a.as.unop.left)
        (rContraction a.as.unop η) (𝟙 a.as.unop.left) (𝟙 a.as.unop.left)
        (by simp [hbase]) (by simp)
    rw [hPcurve, ← Category.assoc, hnat', hIcurve]
    apply Limits.pullback.hom_ext
    · show ((Limits.pullback.fst η.obj.of.obj.curve.toBase (𝟙 a.as.unop.left) ≫
            rContraction a.as.unop η) ≫
          ((Mn1.mapId a).inv.toNatTrans.app
            ((qComponents a.as.unop).obj η)).hom.iso.hom.hom.curve.hom) ≫
        Limits.pullback.fst ((qComponents a.as.unop).obj η).obj.of.obj.curve.toBase
          (𝟙 a.as.unop.left) =
        Limits.pullback.map η.obj.of.obj.curve.toBase (𝟙 a.as.unop.left)
            ((qComponents a.as.unop).obj η).obj.of.obj.curve.toBase (𝟙 a.as.unop.left)
            (rContraction a.as.unop η) (𝟙 a.as.unop.left) (𝟙 a.as.unop.left)
            (by simp [hbase]) (by simp) ≫
          Limits.pullback.fst ((qComponents a.as.unop).obj η).obj.of.obj.curve.toBase
            (𝟙 a.as.unop.left)
      conv_lhs => erw [Category.assoc, Category.assoc]
      simp [hJinv_fst]
    · show ((Limits.pullback.fst η.obj.of.obj.curve.toBase (𝟙 a.as.unop.left) ≫
            rContraction a.as.unop η) ≫
          ((Mn1.mapId a).inv.toNatTrans.app
            ((qComponents a.as.unop).obj η)).hom.iso.hom.hom.curve.hom) ≫
        Limits.pullback.snd ((qComponents a.as.unop).obj η).obj.of.obj.curve.toBase
          (𝟙 a.as.unop.left) =
        Limits.pullback.map η.obj.of.obj.curve.toBase (𝟙 a.as.unop.left)
            ((qComponents a.as.unop).obj η).obj.of.obj.curve.toBase (𝟙 a.as.unop.left)
            (rContraction a.as.unop η) (𝟙 a.as.unop.left) (𝟙 a.as.unop.left)
            (by simp [hbase]) (by simp) ≫
          Limits.pullback.snd ((qComponents a.as.unop).obj η).obj.of.obj.curve.toBase
            (𝟙 a.as.unop.left)
      conv_lhs => erw [Category.assoc, Category.assoc]
      simp [hJinv_snd, hbase, Limits.pullback.condition]
  have hcomp : (qComponents a.as.unop).map ((Mn.mapId a).hom.toNatTrans.app X) ≫
      (Mn1.mapId a).inv.toNatTrans.app ((qComponents a.as.unop).obj X) =
      (c a.as.unop a.as.unop (𝟙 a.as.unop)).hom.app X :=
    congrArg (fun e => e.hom.app X) hPeq
  show (c a.as.unop a.as.unop (𝟙 a.as.unop)).hom.app X ≫
      (Mn1.mapId a).hom.toNatTrans.app ((qComponents a.as.unop).obj X) =
      (qComponents a.as.unop).map ((Mn.mapId a).hom.toNatTrans.app X)
  have hJ : (Mn1.mapId a).inv.toNatTrans.app ((qComponents a.as.unop).obj X) ≫
      (Mn1.mapId a).hom.toNatTrans.app ((qComponents a.as.unop).obj X) =
      𝟙 ((qComponents a.as.unop).obj X) := by
    have h := congrArg (fun τ => τ.app ((qComponents a.as.unop).obj X))
      (Cat.Hom.toNatIso (Mn1.mapId a)).inv_hom_id
    simpa using h
  have h2 : ((qComponents a.as.unop).map ((Mn.mapId a).hom.toNatTrans.app X) ≫
      (Mn1.mapId a).inv.toNatTrans.app ((qComponents a.as.unop).obj X)) ≫
      (Mn1.mapId a).hom.toNatTrans.app ((qComponents a.as.unop).obj X) =
      (qComponents a.as.unop).map ((Mn.mapId a).hom.toNatTrans.app X) := by
    rw [Category.assoc, hJ]
    exact Category.comp_id _
  exact (congrArg (· ≫ (Mn1.mapId a).hom.toNatTrans.app
    ((qComponents a.as.unop).obj X)) hcomp.symm).trans h2

/-- Assemble the fixed-base first-mark stabilization functors with their induced comparisons.
The comparison types depend on the functors, so equality before transport is heterogeneous. -/
@[blueprint "first_mark_slice_contraction.q_slice_coherence"]
theorem firstMarkSliceCoherence
    (Y : SmoothProjectiveComplexVariety)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (n : ℕ) (hn : 1 ≤ n) (hβn : β ≠ 0 ∨ 4 ≤ n) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n - 1) β
    let B := Over (Spec (.of ℂ))
    let Mn := (degreeStableMapProperty Y n β).fullsubcategory
    let Mn1 := (degreeStableMapProperty Y (n - 1) β).fullsubcategory
    ∀ (qComponents : ∀ S : B, Mn.obj ⟨op S⟩ ⥤ Mn1.obj ⟨op S⟩)
      (rContraction : ∀ (S : B) (η : Mn.obj ⟨op S⟩),
        η.obj.of.obj.curve.total ⟶ ((qComponents S).obj η).obj.of.obj.curve.total)
      (hData : FirstMarkSliceQSliceFibers Y β n hn qComponents rContraction)
      (c : ∀ (S T : B) (a : T ⟶ S),
        ((Mn.map a.op.toLoc).toFunctor ⋙ qComponents T) ≅
          (qComponents S ⋙ (Mn1.map a.op.toLoc).toFunctor)),
      FirstMarkSliceQSliceBaseChange Y β n hn qComponents rContraction hData c →
      ∃ (qSlice : Mn ⟶ Mn1),
        qComponents = (fun S : B => (qSlice.app ⟨op S⟩).toFunctor) ∧
        HEq c (fun (S T : B) (a : T ⟶ S) => Cat.Hom.toNatIso (qSlice.naturality a.op.toLoc)) := by
  intro B Mn Mn1 qComponents rContraction hData c hBase
  letI := degreeStableMapProperty_isClosed Y n β
  letI := degreeStableMapProperty_isClosed Y (n - 1) β
  refine ⟨Stacks.CategoryTheory.Pseudofunctor.catStrongTransOfIsLocallyDiscrete _ _
    (fun a => qComponents a.as.unop)
    (fun {a b} f => c a.as.unop b.as.unop f.as.unop) ?_ ?_, rfl, ?_⟩
  · intro a X
    exact firstMarkSliceQSliceId Y β n hn qComponents rContraction hData c hBase a X
  · intro A B C f g X
    set Pcomp : ((Mn.map (g.as.unop ≫ f.as.unop).op.toLoc).toFunctor ⋙
          qComponents C.as.unop) ≅
        (qComponents A.as.unop ⋙
          (Mn1.map (g.as.unop ≫ f.as.unop).op.toLoc).toFunctor) :=
      Functor.isoWhiskerRight (Cat.Hom.toNatIso (Mn.mapComp f g))
          (qComponents C.as.unop) ≪≫
        Functor.associator (Mn.map f).toFunctor (Mn.map g).toFunctor
          (qComponents C.as.unop) ≪≫
        Functor.isoWhiskerLeft (Mn.map f).toFunctor
          (c B.as.unop C.as.unop g.as.unop) ≪≫
        (Functor.associator (Mn.map f).toFunctor (qComponents B.as.unop)
          (Mn1.map g).toFunctor).symm ≪≫
        Functor.isoWhiskerRight (c A.as.unop B.as.unop f.as.unop)
          (Mn1.map g).toFunctor ≪≫
        Functor.associator (qComponents A.as.unop) (Mn1.map f).toFunctor
          (Mn1.map g).toFunctor ≪≫
        Functor.isoWhiskerLeft (qComponents A.as.unop)
          (Cat.Hom.toNatIso (Mn1.mapComp f g)).symm with hPdef
    have hPeq : Pcomp = c A.as.unop C.as.unop (g.as.unop ≫ f.as.unop) := by
      apply (hBase.compatible_iff A.as.unop C.as.unop
        (g.as.unop ≫ f.as.unop) Pcomp).mp
      intro η
      obtain ⟨hbaseA, -, -⟩ := hData.fiber A.as.unop η
      obtain ⟨hbaseB, -, -⟩ := hData.fiber B.as.unop ((Mn.map f).toFunctor.obj η)
      have hφ0hom : ((Mn.mapComp f g).hom.toNatTrans.app η).hom =
          (markedMapPullComp Y.structureMap n f.as.unop g.as.unop).hom.app η.obj := by
        have h1 : ((Mn.mapComp f g).hom.toNatTrans.app η).hom =
            ((markedMapSlicePseudofunctor Y.structureMap n).mapComp f g).hom.toNatTrans.app
              η.obj := rfl
        rw [h1, markedMapSlicePseudofunctor_mapComp_hom_app]
      have hφ0curve : ((Mn.mapComp f g).hom.toNatTrans.app η).hom.iso.hom.hom.curve.hom =
          (Limits.pullbackLeftPullbackSndIso η.obj.of.obj.curve.toBase
            f.as.unop.left g.as.unop.left).inv := by
        have h2 : ((Mn.mapComp f g).hom.toNatTrans.app η).hom.iso.hom.hom.curve.hom =
            ((markedMapPullComp Y.structureMap n f.as.unop g.as.unop).hom.app
              η.obj).iso.hom.hom.curve.hom := by rw [hφ0hom]
        rw [h2]
        exact MarkedMapPrestack.pullComp_hom_curve f.as.unop g.as.unop η.obj
      have hDhom : ((Mn1.mapComp f g).inv.toNatTrans.app
            ((qComponents A.as.unop).obj η)).hom =
          (markedMapPullComp Y.structureMap (n - 1) f.as.unop g.as.unop).inv.app
            ((qComponents A.as.unop).obj η).obj := rfl
      have hDcurve : ((Mn1.mapComp f g).inv.toNatTrans.app
            ((qComponents A.as.unop).obj η)).hom.iso.hom.hom.curve.hom =
          (Limits.pullbackLeftPullbackSndIso
            ((qComponents A.as.unop).obj η).obj.of.obj.curve.toBase
            f.as.unop.left g.as.unop.left).hom := by
        have h2 : ((Mn1.mapComp f g).inv.toNatTrans.app
              ((qComponents A.as.unop).obj η)).hom.iso.hom.hom.curve.hom =
            ((markedMapPullComp Y.structureMap (n - 1) f.as.unop g.as.unop).inv.app
              ((qComponents A.as.unop).obj η).obj).iso.hom.hom.curve.hom := by rw [hDhom]
        rw [h2]
        exact MarkedMapPrestack.pullComp_inv_curve f.as.unop g.as.unop _
      have hφfst : ((Mn.mapComp f g).hom.toNatTrans.app η).hom.iso.hom.hom.curve.hom ≫
            Limits.pullback.fst ((Mn.map f).toFunctor.obj η).obj.of.obj.curve.toBase
              g.as.unop.left ≫
            Limits.pullback.fst η.obj.of.obj.curve.toBase f.as.unop.left =
          Limits.pullback.fst η.obj.of.obj.curve.toBase (g.as.unop ≫ f.as.unop).left := by
        rw [hφ0curve]
        show (Limits.pullbackLeftPullbackSndIso η.obj.of.obj.curve.toBase
              f.as.unop.left g.as.unop.left).inv ≫
            Limits.pullback.fst (Limits.pullback.snd η.obj.of.obj.curve.toBase
              f.as.unop.left) g.as.unop.left ≫
            Limits.pullback.fst η.obj.of.obj.curve.toBase f.as.unop.left =
          Limits.pullback.fst η.obj.of.obj.curve.toBase
            (g.as.unop.left ≫ f.as.unop.left)
        exact Limits.pullbackLeftPullbackSndIso_inv_fst _ _ _
      have hφsnd : ((Mn.mapComp f g).hom.toNatTrans.app η).hom.iso.hom.hom.curve.hom ≫
            Limits.pullback.snd ((Mn.map f).toFunctor.obj η).obj.of.obj.curve.toBase
              g.as.unop.left =
          Limits.pullback.snd η.obj.of.obj.curve.toBase (g.as.unop ≫ f.as.unop).left := by
        rw [hφ0curve]
        show (Limits.pullbackLeftPullbackSndIso η.obj.of.obj.curve.toBase
              f.as.unop.left g.as.unop.left).inv ≫
            Limits.pullback.snd (Limits.pullback.snd η.obj.of.obj.curve.toBase
              f.as.unop.left) g.as.unop.left =
          Limits.pullback.snd η.obj.of.obj.curve.toBase
            (g.as.unop.left ≫ f.as.unop.left)
        exact Limits.pullbackLeftPullbackSndIso_inv_snd_snd _ _ _
      have hDfst : ((Mn1.mapComp f g).inv.toNatTrans.app
              ((qComponents A.as.unop).obj η)).hom.iso.hom.hom.curve.hom ≫
            Limits.pullback.fst ((qComponents A.as.unop).obj η).obj.of.obj.curve.toBase
              (g.as.unop ≫ f.as.unop).left =
          Limits.pullback.fst ((Mn1.map f).toFunctor.obj
              ((qComponents A.as.unop).obj η)).obj.of.obj.curve.toBase g.as.unop.left ≫
            Limits.pullback.fst ((qComponents A.as.unop).obj η).obj.of.obj.curve.toBase
              f.as.unop.left := by
        rw [hDcurve]
        show (Limits.pullbackLeftPullbackSndIso
              ((qComponents A.as.unop).obj η).obj.of.obj.curve.toBase
              f.as.unop.left g.as.unop.left).hom ≫
            Limits.pullback.fst ((qComponents A.as.unop).obj η).obj.of.obj.curve.toBase
              (g.as.unop.left ≫ f.as.unop.left) =
          Limits.pullback.fst (Limits.pullback.snd
              ((qComponents A.as.unop).obj η).obj.of.obj.curve.toBase f.as.unop.left)
              g.as.unop.left ≫
            Limits.pullback.fst ((qComponents A.as.unop).obj η).obj.of.obj.curve.toBase
              f.as.unop.left
        exact Limits.pullbackLeftPullbackSndIso_hom_fst _ _ _
      have hDsnd : ((Mn1.mapComp f g).inv.toNatTrans.app
              ((qComponents A.as.unop).obj η)).hom.iso.hom.hom.curve.hom ≫
            Limits.pullback.snd ((qComponents A.as.unop).obj η).obj.of.obj.curve.toBase
              (g.as.unop ≫ f.as.unop).left =
          Limits.pullback.snd ((Mn1.map f).toFunctor.obj
              ((qComponents A.as.unop).obj η)).obj.of.obj.curve.toBase g.as.unop.left := by
        rw [hDcurve]
        show (Limits.pullbackLeftPullbackSndIso
              ((qComponents A.as.unop).obj η).obj.of.obj.curve.toBase
              f.as.unop.left g.as.unop.left).hom ≫
            Limits.pullback.snd ((qComponents A.as.unop).obj η).obj.of.obj.curve.toBase
              (g.as.unop.left ≫ f.as.unop.left) =
          Limits.pullback.snd (Limits.pullback.snd
              ((qComponents A.as.unop).obj η).obj.of.obj.curve.toBase f.as.unop.left)
              g.as.unop.left
        exact Limits.pullbackLeftPullbackSndIso_hom_snd _ _ _
      have hcompf : rContraction B.as.unop ((Mn.map f).toFunctor.obj η) ≫
            ((c A.as.unop B.as.unop f.as.unop).hom.app η).hom.iso.hom.hom.curve.hom =
          Limits.pullback.map η.obj.of.obj.curve.toBase f.as.unop.left
            ((qComponents A.as.unop).obj η).obj.of.obj.curve.toBase f.as.unop.left
            (rContraction A.as.unop η) (𝟙 _) (𝟙 _) (by simp [hbaseA]) (by simp) :=
        (hBase.compatible_iff A.as.unop B.as.unop f.as.unop
          (c A.as.unop B.as.unop f.as.unop)).mpr rfl η
      have hcompg : rContraction C.as.unop
            ((Mn.map g).toFunctor.obj ((Mn.map f).toFunctor.obj η)) ≫
            ((c B.as.unop C.as.unop g.as.unop).hom.app
              ((Mn.map f).toFunctor.obj η)).hom.iso.hom.hom.curve.hom =
          Limits.pullback.map ((Mn.map f).toFunctor.obj η).obj.of.obj.curve.toBase
              g.as.unop.left
            ((qComponents B.as.unop).obj ((Mn.map f).toFunctor.obj η)).obj.of.obj.curve.toBase
              g.as.unop.left
            (rContraction B.as.unop ((Mn.map f).toFunctor.obj η)) (𝟙 _) (𝟙 _)
            (by simp [hbaseB]) (by simp) :=
        (hBase.compatible_iff B.as.unop C.as.unop g.as.unop
          (c B.as.unop C.as.unop g.as.unop)).mpr rfl _
      have hαbase : ((c A.as.unop B.as.unop f.as.unop).hom.app η).hom.iso.hom.hom.curve.hom ≫
            ((Mn1.map f).toFunctor.obj ((qComponents A.as.unop).obj η)).obj.of.obj.curve.toBase =
          ((qComponents B.as.unop).obj ((Mn.map f).toFunctor.obj η)).obj.of.obj.curve.toBase :=
        ((c A.as.unop B.as.unop f.as.unop).hom.app η).hom.iso.hom.hom.curve.hom_comp_toBase
      have hPBαf : (((Mn1.map g).toFunctor.map
              ((c A.as.unop B.as.unop f.as.unop).hom.app η)).hom.iso.hom.hom.curve.hom) =
          Limits.pullback.map
            ((qComponents B.as.unop).obj ((Mn.map f).toFunctor.obj η)).obj.of.obj.curve.toBase
              g.as.unop.left
            ((Mn1.map f).toFunctor.obj ((qComponents A.as.unop).obj η)).obj.of.obj.curve.toBase
              g.as.unop.left
            (((c A.as.unop B.as.unop f.as.unop).hom.app η).hom.iso.hom.hom.curve.hom)
            (𝟙 _) (𝟙 _) (by rw [Category.comp_id]; exact hαbase.symm) (by simp) := by
        have h1 : (((Mn1.map g).toFunctor.map
              ((c A.as.unop B.as.unop f.as.unop).hom.app η)).hom) =
            (markedMapPull Y.structureMap (n - 1) g.as.unop).map
              ((c A.as.unop B.as.unop f.as.unop).hom.app η).hom := rfl
        rw [h1]
        exact MarkedMapPrestack.pull_map_curve g.as.unop _
      have hnat0 : rContraction C.as.unop
            ((Mn.map (f ≫ g)).toFunctor.obj η) ≫
            ((qComponents C.as.unop).map ((Mn.mapComp f g).hom.toNatTrans.app η)).hom.iso.hom.hom.curve.hom =
          ((Mn.mapComp f g).hom.toNatTrans.app η).hom.iso.hom.hom.curve.hom ≫
            rContraction C.as.unop
              ((Mn.map g).toFunctor.obj ((Mn.map f).toFunctor.obj η)) :=
        hData.naturality C.as.unop ((Mn.mapComp f g).hom.toNatTrans.app η)
      have hPcurve : (Pcomp.hom.app η).hom.iso.hom.hom.curve.hom =
          ((qComponents C.as.unop).map ((Mn.mapComp f g).hom.toNatTrans.app η)).hom.iso.hom.hom.curve.hom ≫
          ((c B.as.unop C.as.unop g.as.unop).hom.app
            ((Mn.map f).toFunctor.obj η)).hom.iso.hom.hom.curve.hom ≫
          (((Mn1.map g).toFunctor.map ((c A.as.unop B.as.unop f.as.unop).hom.app η)).hom.iso.hom.hom.curve.hom) ≫
          ((Mn1.mapComp f g).inv.toNatTrans.app ((qComponents A.as.unop).obj η)).hom.iso.hom.hom.curve.hom := by
        have hPapp : Pcomp.hom.app η =
            (qComponents C.as.unop).map ((Mn.mapComp f g).hom.toNatTrans.app η) ≫
            (c B.as.unop C.as.unop g.as.unop).hom.app ((Mn.map f).toFunctor.obj η) ≫
            (Mn1.map g).toFunctor.map ((c A.as.unop B.as.unop f.as.unop).hom.app η) ≫
            (Mn1.mapComp f g).inv.toNatTrans.app ((qComponents A.as.unop).obj η) := by
          have h0 := congrArg (fun e => e.hom.app η) hPdef
          exact h0
        have step1 : ((qComponents C.as.unop).map ((Mn.mapComp f g).hom.toNatTrans.app η) ≫
              (c B.as.unop C.as.unop g.as.unop).hom.app ((Mn.map f).toFunctor.obj η) ≫
              (Mn1.map g).toFunctor.map ((c A.as.unop B.as.unop f.as.unop).hom.app η) ≫
              (Mn1.mapComp f g).inv.toNatTrans.app ((qComponents A.as.unop).obj η)).hom.iso.hom.hom.curve.hom =
            ((qComponents C.as.unop).map ((Mn.mapComp f g).hom.toNatTrans.app η)).hom.iso.hom.hom.curve.hom ≫
              ((c B.as.unop C.as.unop g.as.unop).hom.app ((Mn.map f).toFunctor.obj η) ≫
                (Mn1.map g).toFunctor.map ((c A.as.unop B.as.unop f.as.unop).hom.app η) ≫
                (Mn1.mapComp f g).inv.toNatTrans.app ((qComponents A.as.unop).obj η)).hom.iso.hom.hom.curve.hom :=
          MarkedMapPrestack.crv_comp _ _
        have step2 : ((c B.as.unop C.as.unop g.as.unop).hom.app ((Mn.map f).toFunctor.obj η) ≫
              (Mn1.map g).toFunctor.map ((c A.as.unop B.as.unop f.as.unop).hom.app η) ≫
              (Mn1.mapComp f g).inv.toNatTrans.app ((qComponents A.as.unop).obj η)).hom.iso.hom.hom.curve.hom =
            ((c B.as.unop C.as.unop g.as.unop).hom.app ((Mn.map f).toFunctor.obj η)).hom.iso.hom.hom.curve.hom ≫
              ((Mn1.map g).toFunctor.map ((c A.as.unop B.as.unop f.as.unop).hom.app η) ≫
                (Mn1.mapComp f g).inv.toNatTrans.app ((qComponents A.as.unop).obj η)).hom.iso.hom.hom.curve.hom :=
          MarkedMapPrestack.crv_comp _ _
        have step3 : ((Mn1.map g).toFunctor.map ((c A.as.unop B.as.unop f.as.unop).hom.app η) ≫
              (Mn1.mapComp f g).inv.toNatTrans.app ((qComponents A.as.unop).obj η)).hom.iso.hom.hom.curve.hom =
            ((Mn1.map g).toFunctor.map ((c A.as.unop B.as.unop f.as.unop).hom.app η)).hom.iso.hom.hom.curve.hom ≫
              ((Mn1.mapComp f g).inv.toNatTrans.app ((qComponents A.as.unop).obj η)).hom.iso.hom.hom.curve.hom :=
          MarkedMapPrestack.crv_comp _ _
        rw [hPapp, step1, step2, step3]
        exact rfl
      have stepα : (((Mn.mapComp f g).hom.toNatTrans.app η).hom.iso.hom.hom.curve.hom ≫
            rContraction C.as.unop
              ((Mn.map g).toFunctor.obj ((Mn.map f).toFunctor.obj η))) ≫
            ((c B.as.unop C.as.unop g.as.unop).hom.app
              ((Mn.map f).toFunctor.obj η)).hom.iso.hom.hom.curve.hom =
          ((Mn.mapComp f g).hom.toNatTrans.app η).hom.iso.hom.hom.curve.hom ≫
            Limits.pullback.map ((Mn.map f).toFunctor.obj η).obj.of.obj.curve.toBase
                g.as.unop.left
              ((qComponents B.as.unop).obj ((Mn.map f).toFunctor.obj η)).obj.of.obj.curve.toBase
                g.as.unop.left
              (rContraction B.as.unop ((Mn.map f).toFunctor.obj η)) (𝟙 _) (𝟙 _)
              (by simp [hbaseB]) (by simp) := by
        erw [Category.assoc, hcompg]
        exact rfl
      have hcompf_suf : ∀ {W : Scheme}
          (h : ((Mn1.map f).toFunctor.obj
              ((qComponents A.as.unop).obj η)).obj.of.obj.curve.total ⟶ W),
          rContraction B.as.unop ((Mn.map f).toFunctor.obj η) ≫
            ((c A.as.unop B.as.unop f.as.unop).hom.app η).hom.iso.hom.hom.curve.hom ≫ h =
          Limits.pullback.map η.obj.of.obj.curve.toBase f.as.unop.left
              ((qComponents A.as.unop).obj η).obj.of.obj.curve.toBase f.as.unop.left
              (rContraction A.as.unop η) (𝟙 _) (𝟙 _) (by simp [hbaseA]) (by simp) ≫ h := by
        intro W h
        erw [← Category.assoc, hcompf]
        exact rfl
      have hφfst_suf : ∀ {W : Scheme} (h : η.obj.of.obj.curve.total ⟶ W),
          ((Mn.mapComp f g).hom.toNatTrans.app η).hom.iso.hom.hom.curve.hom ≫
            Limits.pullback.fst ((Mn.map f).toFunctor.obj η).obj.of.obj.curve.toBase
              g.as.unop.left ≫
            Limits.pullback.fst η.obj.of.obj.curve.toBase f.as.unop.left ≫ h =
          Limits.pullback.fst η.obj.of.obj.curve.toBase (g.as.unop ≫ f.as.unop).left ≫ h := by
        intro W h
        have h2 : (((Mn.mapComp f g).hom.toNatTrans.app η).hom.iso.hom.hom.curve.hom ≫
              Limits.pullback.fst ((Mn.map f).toFunctor.obj η).obj.of.obj.curve.toBase
                g.as.unop.left) ≫
              Limits.pullback.fst η.obj.of.obj.curve.toBase f.as.unop.left =
            Limits.pullback.fst η.obj.of.obj.curve.toBase (g.as.unop ≫ f.as.unop).left := by
          erw [Category.assoc]
          exact hφfst
        erw [← Category.assoc, ← Category.assoc, h2]
        exact rfl
      have hφsnd_suf : ∀ {W : Scheme} (h : C.as.unop.left ⟶ W),
          ((Mn.mapComp f g).hom.toNatTrans.app η).hom.iso.hom.hom.curve.hom ≫
            Limits.pullback.snd ((Mn.map f).toFunctor.obj η).obj.of.obj.curve.toBase
              g.as.unop.left ≫ h =
          Limits.pullback.snd η.obj.of.obj.curve.toBase (g.as.unop ≫ f.as.unop).left ≫ h := by
        intro W h
        erw [← Category.assoc, hφsnd]
        exact rfl
      have stepαfst : Limits.pullback.map
              ((qComponents B.as.unop).obj ((Mn.map f).toFunctor.obj η)).obj.of.obj.curve.toBase
                g.as.unop.left
              ((Mn1.map f).toFunctor.obj ((qComponents A.as.unop).obj η)).obj.of.obj.curve.toBase
                g.as.unop.left
              (((c A.as.unop B.as.unop f.as.unop).hom.app η).hom.iso.hom.hom.curve.hom)
              (𝟙 _) (𝟙 _) (by rw [Category.comp_id]; exact hαbase.symm) (by simp) ≫
            (Limits.pullback.fst ((Mn1.map f).toFunctor.obj
                ((qComponents A.as.unop).obj η)).obj.of.obj.curve.toBase g.as.unop.left ≫
              Limits.pullback.fst ((qComponents A.as.unop).obj η).obj.of.obj.curve.toBase
                f.as.unop.left) =
          Limits.pullback.fst
              ((qComponents B.as.unop).obj ((Mn.map f).toFunctor.obj η)).obj.of.obj.curve.toBase
                g.as.unop.left ≫
            (((c A.as.unop B.as.unop f.as.unop).hom.app η).hom.iso.hom.hom.curve.hom ≫
              Limits.pullback.fst ((qComponents A.as.unop).obj η).obj.of.obj.curve.toBase
                f.as.unop.left) :=
        Stacks.CategoryTheory.Limits.pullback.map_fst_assoc _ _ _ _ _ _ _ _ _ _
      have stepRfst : Limits.pullback.map ((Mn.map f).toFunctor.obj η).obj.of.obj.curve.toBase
              g.as.unop.left
            ((qComponents B.as.unop).obj ((Mn.map f).toFunctor.obj η)).obj.of.obj.curve.toBase
              g.as.unop.left
            (rContraction B.as.unop ((Mn.map f).toFunctor.obj η)) (𝟙 _) (𝟙 _)
            (by simp [hbaseB]) (by simp) ≫
            (Limits.pullback.fst
                ((qComponents B.as.unop).obj ((Mn.map f).toFunctor.obj η)).obj.of.obj.curve.toBase
                  g.as.unop.left ≫
              (((c A.as.unop B.as.unop f.as.unop).hom.app η).hom.iso.hom.hom.curve.hom ≫
                Limits.pullback.fst ((qComponents A.as.unop).obj η).obj.of.obj.curve.toBase
                  f.as.unop.left)) =
          Limits.pullback.fst ((Mn.map f).toFunctor.obj η).obj.of.obj.curve.toBase
              g.as.unop.left ≫
            (rContraction B.as.unop ((Mn.map f).toFunctor.obj η) ≫
              (((c A.as.unop B.as.unop f.as.unop).hom.app η).hom.iso.hom.hom.curve.hom ≫
                Limits.pullback.fst ((qComponents A.as.unop).obj η).obj.of.obj.curve.toBase
                  f.as.unop.left)) :=
        Stacks.CategoryTheory.Limits.pullback.map_fst_assoc _ _ _ _ _ _ _ _ _ _
      have stepFf : Limits.pullback.map η.obj.of.obj.curve.toBase f.as.unop.left
              ((qComponents A.as.unop).obj η).obj.of.obj.curve.toBase f.as.unop.left
              (rContraction A.as.unop η) (𝟙 _) (𝟙 _) (by simp [hbaseA]) (by simp) ≫
            Limits.pullback.fst ((qComponents A.as.unop).obj η).obj.of.obj.curve.toBase
              f.as.unop.left =
          Limits.pullback.fst η.obj.of.obj.curve.toBase f.as.unop.left ≫
            rContraction A.as.unop η :=
        Stacks.CategoryTheory.Limits.pullback.map_fst _ _ _ _ _ _ _ _ _
      have stepCompfst : Limits.pullback.map η.obj.of.obj.curve.toBase
              (g.as.unop ≫ f.as.unop).left
            ((qComponents A.as.unop).obj η).obj.of.obj.curve.toBase
              (g.as.unop ≫ f.as.unop).left
            (rContraction A.as.unop η) (𝟙 _) (𝟙 _) (by simp [hbaseA]) (by simp) ≫
            Limits.pullback.fst ((qComponents A.as.unop).obj η).obj.of.obj.curve.toBase
              (g.as.unop ≫ f.as.unop).left =
          Limits.pullback.fst η.obj.of.obj.curve.toBase (g.as.unop ≫ f.as.unop).left ≫
            rContraction A.as.unop η :=
        Stacks.CategoryTheory.Limits.pullback.map_fst _ _ _ _ _ _ _ _ _
      have stepαsnd : Limits.pullback.map
              ((qComponents B.as.unop).obj ((Mn.map f).toFunctor.obj η)).obj.of.obj.curve.toBase
                g.as.unop.left
              ((Mn1.map f).toFunctor.obj ((qComponents A.as.unop).obj η)).obj.of.obj.curve.toBase
                g.as.unop.left
              (((c A.as.unop B.as.unop f.as.unop).hom.app η).hom.iso.hom.hom.curve.hom)
              (𝟙 _) (𝟙 _) (by rw [Category.comp_id]; exact hαbase.symm) (by simp) ≫
            Limits.pullback.snd ((Mn1.map f).toFunctor.obj
                ((qComponents A.as.unop).obj η)).obj.of.obj.curve.toBase g.as.unop.left =
          Limits.pullback.snd
              ((qComponents B.as.unop).obj ((Mn.map f).toFunctor.obj η)).obj.of.obj.curve.toBase
                g.as.unop.left ≫ (𝟙 _) :=
        Stacks.CategoryTheory.Limits.pullback.map_snd _ _ _ _ _ _ _ _ _
      have stepRsnd : Limits.pullback.map ((Mn.map f).toFunctor.obj η).obj.of.obj.curve.toBase
              g.as.unop.left
            ((qComponents B.as.unop).obj ((Mn.map f).toFunctor.obj η)).obj.of.obj.curve.toBase
              g.as.unop.left
            (rContraction B.as.unop ((Mn.map f).toFunctor.obj η)) (𝟙 _) (𝟙 _)
            (by simp [hbaseB]) (by simp) ≫
            (Limits.pullback.snd
                ((qComponents B.as.unop).obj ((Mn.map f).toFunctor.obj η)).obj.of.obj.curve.toBase
                  g.as.unop.left ≫ (𝟙 _)) =
          Limits.pullback.snd ((Mn.map f).toFunctor.obj η).obj.of.obj.curve.toBase
              g.as.unop.left ≫ ((𝟙 _) ≫ (𝟙 _)) :=
        Stacks.CategoryTheory.Limits.pullback.map_snd_assoc _ _ _ _ _ _ _ _ _ _
      have stepRsndPlain : Limits.pullback.map ((Mn.map f).toFunctor.obj η).obj.of.obj.curve.toBase
              g.as.unop.left
            ((qComponents B.as.unop).obj ((Mn.map f).toFunctor.obj η)).obj.of.obj.curve.toBase
              g.as.unop.left
            (rContraction B.as.unop ((Mn.map f).toFunctor.obj η)) (𝟙 _) (𝟙 _)
            (by simp [hbaseB]) (by simp) ≫
            Limits.pullback.snd
              ((qComponents B.as.unop).obj ((Mn.map f).toFunctor.obj η)).obj.of.obj.curve.toBase
                g.as.unop.left =
          Limits.pullback.snd ((Mn.map f).toFunctor.obj η).obj.of.obj.curve.toBase
              g.as.unop.left ≫ (𝟙 _) :=
        Stacks.CategoryTheory.Limits.pullback.map_snd _ _ _ _ _ _ _ _ _
      have stepCompsnd : Limits.pullback.map η.obj.of.obj.curve.toBase
              (g.as.unop ≫ f.as.unop).left
            ((qComponents A.as.unop).obj η).obj.of.obj.curve.toBase
              (g.as.unop ≫ f.as.unop).left
            (rContraction A.as.unop η) (𝟙 _) (𝟙 _) (by simp [hbaseA]) (by simp) ≫
            Limits.pullback.snd ((qComponents A.as.unop).obj η).obj.of.obj.curve.toBase
              (g.as.unop ≫ f.as.unop).left =
          Limits.pullback.snd η.obj.of.obj.curve.toBase (g.as.unop ≫ f.as.unop).left ≫
            (𝟙 _) :=
        Stacks.CategoryTheory.Limits.pullback.map_snd _ _ _ _ _ _ _ _ _
      show rContraction C.as.unop
            ((Mn.map (f ≫ g)).toFunctor.obj η) ≫
            (Pcomp.hom.app η).hom.iso.hom.hom.curve.hom =
          Limits.pullback.map η.obj.of.obj.curve.toBase (g.as.unop ≫ f.as.unop).left
            ((qComponents A.as.unop).obj η).obj.of.obj.curve.toBase
              (g.as.unop ≫ f.as.unop).left
            (rContraction A.as.unop η) (𝟙 _) (𝟙 _) (by simp [hbaseA]) (by simp)
      rw [hPcurve]
      erw [← Category.assoc, ← Category.assoc, ← Category.assoc, hnat0, stepα, hPBαf]
      apply Limits.pullback.hom_ext
      · show (((((Mn.mapComp f g).hom.toNatTrans.app η).hom.iso.hom.hom.curve.hom ≫
              Limits.pullback.map ((Mn.map f).toFunctor.obj η).obj.of.obj.curve.toBase
                  g.as.unop.left
                ((qComponents B.as.unop).obj ((Mn.map f).toFunctor.obj η)).obj.of.obj.curve.toBase
                  g.as.unop.left
                (rContraction B.as.unop ((Mn.map f).toFunctor.obj η)) (𝟙 _) (𝟙 _)
                (by simp [hbaseB]) (by simp)) ≫
            Limits.pullback.map
              ((qComponents B.as.unop).obj ((Mn.map f).toFunctor.obj η)).obj.of.obj.curve.toBase
                g.as.unop.left
              ((Mn1.map f).toFunctor.obj ((qComponents A.as.unop).obj η)).obj.of.obj.curve.toBase
                g.as.unop.left
              (((c A.as.unop B.as.unop f.as.unop).hom.app η).hom.iso.hom.hom.curve.hom)
              (𝟙 _) (𝟙 _) (by rw [Category.comp_id]; exact hαbase.symm) (by simp)) ≫
          ((Mn1.mapComp f g).inv.toNatTrans.app ((qComponents A.as.unop).obj η)).hom.iso.hom.hom.curve.hom) ≫
          Limits.pullback.fst ((qComponents A.as.unop).obj η).obj.of.obj.curve.toBase
            (g.as.unop ≫ f.as.unop).left =
        Limits.pullback.map η.obj.of.obj.curve.toBase (g.as.unop ≫ f.as.unop).left
            ((qComponents A.as.unop).obj η).obj.of.obj.curve.toBase
              (g.as.unop ≫ f.as.unop).left
            (rContraction A.as.unop η) (𝟙 _) (𝟙 _) (by simp [hbaseA]) (by simp) ≫
          Limits.pullback.fst ((qComponents A.as.unop).obj η).obj.of.obj.curve.toBase
            (g.as.unop ≫ f.as.unop).left
        conv_lhs => erw [Category.assoc, Category.assoc, Category.assoc]
        erw [hDfst]
        simp only [stepαfst, stepRfst, hcompf_suf, stepFf, stepCompfst, hφfst_suf]
        refine (congrArg (fun t => ((Mn.mapComp f g).hom.toNatTrans.app η).hom.iso.hom.hom.curve.hom ≫ t)
          stepRfst).trans ?_
        refine (congrArg (fun t => ((Mn.mapComp f g).hom.toNatTrans.app η).hom.iso.hom.hom.curve.hom ≫
            Limits.pullback.fst ((Mn.map f).toFunctor.obj η).obj.of.obj.curve.toBase
              g.as.unop.left ≫ t) (hcompf_suf _)).trans ?_
        refine (congrArg (fun t => ((Mn.mapComp f g).hom.toNatTrans.app η).hom.iso.hom.hom.curve.hom ≫
            Limits.pullback.fst ((Mn.map f).toFunctor.obj η).obj.of.obj.curve.toBase
              g.as.unop.left ≫ t) stepFf).trans ?_
        exact hφfst_suf _
      · show (((((Mn.mapComp f g).hom.toNatTrans.app η).hom.iso.hom.hom.curve.hom ≫
              Limits.pullback.map ((Mn.map f).toFunctor.obj η).obj.of.obj.curve.toBase
                  g.as.unop.left
                ((qComponents B.as.unop).obj ((Mn.map f).toFunctor.obj η)).obj.of.obj.curve.toBase
                  g.as.unop.left
                (rContraction B.as.unop ((Mn.map f).toFunctor.obj η)) (𝟙 _) (𝟙 _)
                (by simp [hbaseB]) (by simp)) ≫
            Limits.pullback.map
              ((qComponents B.as.unop).obj ((Mn.map f).toFunctor.obj η)).obj.of.obj.curve.toBase
                g.as.unop.left
              ((Mn1.map f).toFunctor.obj ((qComponents A.as.unop).obj η)).obj.of.obj.curve.toBase
                g.as.unop.left
              (((c A.as.unop B.as.unop f.as.unop).hom.app η).hom.iso.hom.hom.curve.hom)
              (𝟙 _) (𝟙 _) (by rw [Category.comp_id]; exact hαbase.symm) (by simp)) ≫
          ((Mn1.mapComp f g).inv.toNatTrans.app ((qComponents A.as.unop).obj η)).hom.iso.hom.hom.curve.hom) ≫
          Limits.pullback.snd ((qComponents A.as.unop).obj η).obj.of.obj.curve.toBase
            (g.as.unop ≫ f.as.unop).left =
        Limits.pullback.map η.obj.of.obj.curve.toBase (g.as.unop ≫ f.as.unop).left
            ((qComponents A.as.unop).obj η).obj.of.obj.curve.toBase
              (g.as.unop ≫ f.as.unop).left
            (rContraction A.as.unop η) (𝟙 _) (𝟙 _) (by simp [hbaseA]) (by simp) ≫
          Limits.pullback.snd ((qComponents A.as.unop).obj η).obj.of.obj.curve.toBase
            (g.as.unop ≫ f.as.unop).left
        conv_lhs => erw [Category.assoc, Category.assoc, Category.assoc]
        erw [hDsnd]
        simp only [stepαsnd, stepRsnd, hφsnd_suf, stepCompsnd, Category.comp_id,
          Category.id_comp]
        refine (congrArg (fun t => ((Mn.mapComp f g).hom.toNatTrans.app η).hom.iso.hom.hom.curve.hom ≫ t)
          stepRsndPlain).trans ?_
        refine (hφsnd_suf _).trans ?_
        exact Category.comp_id _
    have hcomp : (qComponents C.as.unop).map ((Mn.mapComp f g).hom.toNatTrans.app X) ≫
        (c B.as.unop C.as.unop g.as.unop).hom.app ((Mn.map f).toFunctor.obj X) ≫
        (Mn1.map g).toFunctor.map ((c A.as.unop B.as.unop f.as.unop).hom.app X) ≫
        (Mn1.mapComp f g).inv.toNatTrans.app ((qComponents A.as.unop).obj X) =
        (c A.as.unop C.as.unop (g.as.unop ≫ f.as.unop)).hom.app X := by
      have h0 := congrArg (fun e => e.hom.app X) hPeq
      simp [hPdef] at h0
      exact h0
    show (c A.as.unop C.as.unop (g.as.unop ≫ f.as.unop)).hom.app X ≫
        (Mn1.mapComp f g).hom.toNatTrans.app ((qComponents A.as.unop).obj X) =
        (qComponents C.as.unop).map ((Mn.mapComp f g).hom.toNatTrans.app X) ≫
        (c B.as.unop C.as.unop g.as.unop).hom.app ((Mn.map f).toFunctor.obj X) ≫
        (Mn1.map g).toFunctor.map ((c A.as.unop B.as.unop f.as.unop).hom.app X)
    have hJ : (Mn1.mapComp f g).inv.toNatTrans.app ((qComponents A.as.unop).obj X) ≫
        (Mn1.mapComp f g).hom.toNatTrans.app ((qComponents A.as.unop).obj X) =
        𝟙 _ := by
      have h := congrArg (fun τ => τ.app ((qComponents A.as.unop).obj X))
        (Cat.Hom.toNatIso (Mn1.mapComp f g)).inv_hom_id
      simpa using h
    have h2 : ((qComponents C.as.unop).map ((Mn.mapComp f g).hom.toNatTrans.app X) ≫
        (c B.as.unop C.as.unop g.as.unop).hom.app ((Mn.map f).toFunctor.obj X) ≫
        (Mn1.map g).toFunctor.map ((c A.as.unop B.as.unop f.as.unop).hom.app X) ≫
        (Mn1.mapComp f g).inv.toNatTrans.app ((qComponents A.as.unop).obj X)) ≫
        (Mn1.mapComp f g).hom.toNatTrans.app ((qComponents A.as.unop).obj X) =
        (qComponents C.as.unop).map ((Mn.mapComp f g).hom.toNatTrans.app X) ≫
        (c B.as.unop C.as.unop g.as.unop).hom.app ((Mn.map f).toFunctor.obj X) ≫
        (Mn1.map g).toFunctor.map ((c A.as.unop B.as.unop f.as.unop).hom.app X) := by
      erw [Category.assoc, Category.assoc, Category.assoc, hJ, Category.comp_id]
      rfl
    exact (congrArg (· ≫ (Mn1.mapComp f g).hom.toNatTrans.app
      ((qComponents A.as.unop).obj X)) hcomp.symm).trans h2
  · rfl

end HodgeAtoms.Stack
