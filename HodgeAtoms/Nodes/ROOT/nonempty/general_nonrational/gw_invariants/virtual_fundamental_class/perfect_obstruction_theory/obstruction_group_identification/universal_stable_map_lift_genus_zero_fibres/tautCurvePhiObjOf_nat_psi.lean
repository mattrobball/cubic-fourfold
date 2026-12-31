module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.hasAffineNodalSchemeCharts
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.space_rep_of_atlas.comp_scheme_map
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.space_rep_of_atlas.unique
import HodgeAtoms.Nodes.«def».stack_layer.space_representation_iso_over_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.hasAffineNodalSchemeCharts.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_to_of_presheaf
import StacksFrontier.AlgebraicGeometry.Spaces.PointsAndCoverings.GeometricPoints
import HodgeAtoms.Nodes.«def».stack_layer.genus_zero.pullback
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.g
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.api.markedMapPull_isPullback_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_universal_curve.tautological_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.universal_stable_map_lift_genus_zero_fibres.sliceExtension_mk_pull_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_pullback_public.schemeStackObj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.universal_stable_map_lift_genus_zero_fibres.spaceRep_point_family
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.universal_stable_map_lift_genus_zero_fibres.tautCurveData
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.is_prestack
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.api
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans.liftStrongTrans_api
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift.catULift_map_api
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift
import StacksFrontier.AlgebraicGeometry.Spaces.RelativeMorphism
import HodgeAtoms.Nodes.«def».stack_layer.lift_strong_trans_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.universal_stable_map_lift_genus_zero_fibres.naturality_general

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Limits Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false in
theorem tautCurvePhiObjOf_nat_psiexists
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    [(degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (U : NodalSchemeChart (X := twoFibreProductStack p q)
      (S := (stableMapDMRealization Y n β).X) (TauCeti.Stack.twoFiberProduct.fst p q))
    (D : TautCurveData Y n β p q U)
    {b b' : Scheme.{0}} (s : b' ⟶ b)
    (u : b ⟶ U.base)
    (φ : b ⟶ (tautCurveChartXi Y n β p q U).obj.of.obj.curve.total)
    (hφ : φ ≫ (tautCurveChartXi Y n β p q U).obj.of.obj.curve.toBase = u) :
  let c := (tautCurveChartXi Y n β p q U).obj.of.obj.curve.toBase
  let T : Over (Spec (.of ℂ)) := Over.mk (u ≫ tautCurveChartG Y n β p q U)
  let T' : Over (Spec (.of ℂ)) := Over.mk ((s ≫ u) ≫ tautCurveChartG Y n β p q U)
  let a : T ⟶ Over.mk (tautCurveChartG Y n β p q U) := Over.homMk u rfl
  let t : T' ⟶ T :=
    Over.homMk s (Category.assoc s u (tautCurveChartG Y n β p q U)).symm
  let hφ' : (s ≫ φ) ≫ c = s ≫ u := by rw [Category.assoc, hφ]
  let x := D.xOf Y n β p q U b u φ hφ
  let x' := D.xOf Y n β p q U b' (s ≫ u) (s ≫ φ) hφ'
  let d := D.eOfDown Y n β p q U b u φ hφ
  let d' := D.eOfDown Y n β p q U b' (s ≫ u) (s ≫ φ) hφ'
  let m := D.phiObjOf Y n β p q U b u φ hφ
  let m' := D.phiObjOf Y n β p q U b' (s ≫ u) (s ≫ φ) hφ'
  let Mapped := (TauCeti.Stack.twoFiberProduct.map.{1, 0}
    (TauCeti.Stack.twoFiberProduct.fst p q) U.toBase s.op).obj m
  let y := (((tautologicalCurve Y n β).1.map t.op.toLoc).toFunctor).obj x
  let C := (Cat.Hom.toNatIso (((degreeStableMapProperty Y n β).fullsubcategory).mapComp
    a.op.toLoc t.op.toLoc)).app (tautCurveChartXi Y n β p q U)
  let k := ((((degreeStableMapProperty Y n β).fullsubcategory.map t.op.toLoc).toFunctor).mapIso d) ≪≫ C.symm
  let Cobj := ↑(((degreeStableMapProperty Y n β).fullsubcategory).obj ⟨op T'⟩)
    ∃ ψ : x' ≅ y, ψ.hom.fst.down = d'.hom ≫ k.inv := by
  let c := (tautCurveChartXi Y n β p q U).obj.of.obj.curve.toBase
  let T : Over (Spec (.of ℂ)) := Over.mk (u ≫ tautCurveChartG Y n β p q U)
  let T' : Over (Spec (.of ℂ)) := Over.mk ((s ≫ u) ≫ tautCurveChartG Y n β p q U)
  let a : T ⟶ Over.mk (tautCurveChartG Y n β p q U) := Over.homMk u rfl
  let t : T' ⟶ T :=
    Over.homMk s (Category.assoc s u (tautCurveChartG Y n β p q U)).symm
  have hφ' : (s ≫ φ) ≫ c = s ≫ u := by rw [Category.assoc, hφ]
  let x := D.xOf Y n β p q U b u φ hφ
  let x' := D.xOf Y n β p q U b' (s ≫ u) (s ≫ φ) hφ'
  let d := D.eOfDown Y n β p q U b u φ hφ
  let d' := D.eOfDown Y n β p q U b' (s ≫ u) (s ≫ φ) hφ'
  let m := D.phiObjOf Y n β p q U b u φ hφ
  let m' := D.phiObjOf Y n β p q U b' (s ≫ u) (s ≫ φ) hφ'
  let Mapped := (TauCeti.Stack.twoFiberProduct.map.{1, 0}
    (TauCeti.Stack.twoFiberProduct.fst p q) U.toBase s.op).obj m
  let y := (((tautologicalCurve Y n β).1.map t.op.toLoc).toFunctor).obj x
  let C := (Cat.Hom.toNatIso (((degreeStableMapProperty Y n β).fullsubcategory).mapComp
    a.op.toLoc t.op.toLoc)).app (tautCurveChartXi Y n β p q U)
  let k := ((((degreeStableMapProperty Y n β).fullsubcategory.map t.op.toLoc).toFunctor).mapIso d) ≪≫ C.symm
  let Cobj := ↑(((degreeStableMapProperty Y n β).fullsubcategory).obj ⟨op T'⟩)
  have cr_comp : ∀ {A B Z : Cobj} (f : A ⟶ B) (g : B ⟶ Z),
      (f ≫ g).hom.iso.hom.hom.curve.hom =
        f.hom.iso.hom.hom.curve.hom ≫ g.hom.iso.hom.hom.curve.hom := by
    intro A B Z f g
    rw [show (f ≫ g).hom = f.hom ≫ g.hom from rfl]
    exact MarkedMapPrestack.crv_comp f.hom g.hom
  have cr_id : ∀ (A : Cobj),
      (CategoryTheory.InducedCategory.Hom.hom (𝟙 A)).iso.hom.hom.curve.hom = 𝟙 _ := by
    intro A
    rw [ObjectProperty.FullSubcategory.id_hom]
    rfl
  have hCmem : C.hom.hom = (markedMapPullComp Y.structureMap n a t).hom.app (tautCurveChartXi Y n β p q U).obj := by
    have h1 : C = ((degreeStableMapProperty Y n β).mapComp a.op.toLoc t.op.toLoc).app (tautCurveChartXi Y n β p q U) := by
      simp only [C, CategoryTheory.Pseudofunctor.ObjectProperty.fullsubcategory_mapComp,
        CategoryTheory.Cat.Hom.toNatIso_isoMk]
    rw [h1]
    change ((((degreeStableMapProperty Y n β).mapComp a.op.toLoc t.op.toLoc).hom.app (tautCurveChartXi Y n β p q U)).hom) = _
    rw [CategoryTheory.Pseudofunctor.ObjectProperty.mapComp_hom_app]
    simp only [CategoryTheory.ObjectProperty.homMk_hom,
      markedMapSlicePseudofunctor_mapComp_hom_app]
    rfl
  have hCcurve : C.hom.hom.iso.hom.hom.curve.hom =
      (pullbackLeftPullbackSndIso c u s).inv := by
    rw [hCmem]
    exact MarkedMapPrestack.pullComp_hom_curve a t (tautCurveChartXi Y n β p q U).obj
  have hCinvcurve : C.symm.hom.hom.iso.hom.hom.curve.hom =
      (pullbackLeftPullbackSndIso c u s).hom := by
    have hkinv : C.hom.hom.iso.hom.hom.curve.hom ≫
        C.inv.hom.iso.hom.hom.curve.hom = 𝟙 _ := by
      have h := congrArg (fun m => m.hom.iso.hom.hom.curve.hom) C.hom_inv_id
      rwa [cr_comp, cr_id] at h
    have hsymm : C.symm.hom = C.inv := rfl
    rw [hsymm]
    have h1 : (pullbackLeftPullbackSndIso c u s).inv ≫
        C.inv.hom.iso.hom.hom.curve.hom = 𝟙 _ := by
      rw [← hCcurve]
      exact hkinv
    have h2 : (pullbackLeftPullbackSndIso c u s).inv ≫
        (pullbackLeftPullbackSndIso c u s).hom = 𝟙 _ :=
      (pullbackLeftPullbackSndIso c u s).inv_hom_id
    exact (cancel_epi (pullbackLeftPullbackSndIso c u s).inv).mp (h1.trans h2.symm)
  have hRMhom :
      (((((degreeStableMapProperty Y n β).fullsubcategory.map t.op.toLoc).toFunctor).map d.hom).hom) =
        (markedMapPull Y.structureMap n t).map d.hom.hom := by
    change (((degreeStableMapProperty Y n β).map t.op.toLoc).map d.hom).hom =
      (markedMapPull Y.structureMap n t).map d.hom.hom
    rfl
  have hRMcurve :
      (((((degreeStableMapProperty Y n β).fullsubcategory.map t.op.toLoc).toFunctor).map
          d.hom).hom.iso.hom.hom.curve.hom) =
        pullback.map (TautCurveData.xOf Y n β p q U D b u φ hφ).fst.obj.of.obj.curve.toBase s
          (tautCurveΞ Y n β p q U b u).obj.of.obj.curve.toBase s
          d.hom.hom.iso.hom.hom.curve.hom (𝟙 b') (𝟙 b) (by simp) (by simp) := by
    rw [hRMhom]
    have hpc := MarkedMapPrestack.pull_map_curve (sY := Y.structureMap) (n := n) (a := t)
      (X := (TautCurveData.xOf Y n β p q U D b u φ hφ).fst.obj)
      (X' := (tautCurveΞ Y n β p q U b u).obj) d.hom.hom
    convert hpc using 2 <;>
      first | rfl | simp only [t, T', T, CategoryTheory.Over.homMk_left, CategoryTheory.Over.mk_left,
        CategoryTheory.Pseudofunctor.ObjectProperty.fullsubcategory_toPrelaxFunctor_toPrelaxFunctorStruct_toPrefunctor_map_toFunctor,
        CategoryTheory.Pseudofunctor.ObjectProperty.map_obj_obj]
  have hk : k.hom.hom.iso.hom.hom.curve.hom ≫ pullback.fst c (s ≫ u) =
      pullback.fst x.fst.obj.of.obj.curve.toBase s ≫
        d.hom.hom.iso.hom.hom.curve.hom ≫ pullback.fst c u := by
    have hkcr : k.hom.hom.iso.hom.hom.curve.hom =
        ((((degreeStableMapProperty Y n β).fullsubcategory.map t.op.toLoc).toFunctor).map
          d.hom).hom.iso.hom.hom.curve.hom ≫ (pullbackLeftPullbackSndIso c u s).hom := by
      show (((((degreeStableMapProperty Y n β).fullsubcategory.map t.op.toLoc).toFunctor).mapIso d).hom ≫
          (C.symm).hom).hom.iso.hom.hom.curve.hom = _
      rw [cr_comp]
      rw [show ((((degreeStableMapProperty Y n β).fullsubcategory.map t.op.toLoc).toFunctor).mapIso d).hom =
          ((((degreeStableMapProperty Y n β).fullsubcategory.map t.op.toLoc).toFunctor).map d.hom) from rfl]
      rw [hCinvcurve]
    calc k.hom.hom.iso.hom.hom.curve.hom ≫ pullback.fst c (s ≫ u)
        = (((((degreeStableMapProperty Y n β).fullsubcategory.map t.op.toLoc).toFunctor).map
            d.hom).hom.iso.hom.hom.curve.hom ≫ (pullbackLeftPullbackSndIso c u s).hom) ≫
            pullback.fst c (s ≫ u) := by rw [hkcr]
      _ = ((((degreeStableMapProperty Y n β).fullsubcategory.map t.op.toLoc).toFunctor).map
            d.hom).hom.iso.hom.hom.curve.hom ≫
          ((pullbackLeftPullbackSndIso c u s).hom ≫ pullback.fst c (s ≫ u)) := by
            rw [Category.assoc]
      _ = ((((degreeStableMapProperty Y n β).fullsubcategory.map t.op.toLoc).toFunctor).map
            d.hom).hom.iso.hom.hom.curve.hom ≫
          (pullback.fst (pullback.snd c u) s ≫ pullback.fst c u) := by
            rw [pullbackLeftPullbackSndIso_hom_fst]
      _ = pullback.fst x.fst.obj.of.obj.curve.toBase s ≫
            d.hom.hom.iso.hom.hom.curve.hom ≫ pullback.fst c u := by
            rw [← Category.assoc, hRMcurve]
            rw [show pullback.fst (pullback.snd c u) s =
              pullback.fst (tautCurveΞ Y n β p q U b u).obj.of.obj.curve.toBase s from rfl]
            rw [Stacks.CategoryTheory.Limits.pullback.map_fst]
            rw [Category.assoc]
  have hz : D.sec T' y ≫ k.hom.hom.iso.hom.hom.curve.hom =
      D.zOf Y n β p q U b' (s ≫ u) (s ≫ φ) hφ' := by
    apply CategoryTheory.Limits.pullback.hom_ext
      (f := c) (g := s ≫ u)
    · -- first projection
      have hsecMap_t : D.sec T' y ≫ pullback.fst x.fst.obj.of.obj.curve.toBase s =
          s ≫ D.sec T x := by
        simpa only [t, CategoryTheory.Over.homMk_left] using D.hsecMap t x
      have hcomb : D.sec T x ≫ (d.hom.hom.iso.hom.hom.curve.hom ≫ pullback.fst c u) = φ := by
        rw [← Category.assoc, D.hxOf Y n β p q U b u φ hφ,
          D.hzOf_fst Y n β p q U b u φ hφ]
      simp only [Category.assoc]
      rw [hk, ← Category.assoc, hsecMap_t, Category.assoc, hcomb,
        D.hzOf_fst Y n β p q U b' (s ≫ u) (s ≫ φ) hφ']
    · -- second projection
      have htoBase : k.hom.hom.iso.hom.hom.curve.hom ≫ pullback.snd c (s ≫ u) =
          y.fst.obj.of.obj.curve.toBase :=
        k.hom.hom.iso.hom.hom.curve.hom_comp_toBase
      simp only [Category.assoc]
      rw [htoBase, D.hsecBase T' y]
      exact (D.hzOf_base Y n β p q U b' (s ≫ u) (s ≫ φ) hφ').symm
  have hψexists : ∃ ψ : x' ≅ y, ψ.hom.fst.down = d'.hom ≫ k.inv := by
    let φf : x'.fst ⟶ y.fst := ULift.up (d'.hom ≫ k.inv)
    have hx' : D.sec T' x' ≫ d'.hom.hom.iso.hom.hom.curve.hom =
        D.zOf Y n β p q U b' (s ≫ u) (s ≫ φ) hφ' :=
      D.hxOf Y n β p q U b' (s ≫ u) (s ≫ φ) hφ'
    have hsecfwd : D.sec T' x' ≫ φf.down.hom.iso.hom.hom.curve.hom = D.sec T' y := by
      have hkinv : k.hom.hom.iso.hom.hom.curve.hom ≫
          k.inv.hom.iso.hom.hom.curve.hom = 𝟙 _ := by
        have h := congrArg (fun m => m.hom.iso.hom.hom.curve.hom) k.hom_inv_id
        rwa [cr_comp, cr_id] at h
      have hcr : (d'.hom ≫ k.inv).hom.iso.hom.hom.curve.hom =
          d'.hom.hom.iso.hom.hom.curve.hom ≫ k.inv.hom.iso.hom.hom.curve.hom :=
        cr_comp d'.hom k.inv
      calc D.sec T' x' ≫ φf.down.hom.iso.hom.hom.curve.hom
          = D.sec T' x' ≫ (d'.hom ≫ k.inv).hom.iso.hom.hom.curve.hom := rfl
        _ = D.sec T' x' ≫ (d'.hom.hom.iso.hom.hom.curve.hom ≫
              k.inv.hom.iso.hom.hom.curve.hom) :=
              congrArg (fun m => D.sec T' x' ≫ m) hcr
        _ = (D.sec T' x' ≫ d'.hom.hom.iso.hom.hom.curve.hom) ≫
              k.inv.hom.iso.hom.hom.curve.hom := (Category.assoc _ _ _).symm
        _ = D.zOf Y n β p q U b' (s ≫ u) (s ≫ φ) hφ' ≫
              k.inv.hom.iso.hom.hom.curve.hom :=
              congrArg (fun m => m ≫ k.inv.hom.iso.hom.hom.curve.hom) hx'
        _ = (D.sec T' y ≫ k.hom.hom.iso.hom.hom.curve.hom) ≫
              k.inv.hom.iso.hom.hom.curve.hom :=
              congrArg (fun m => m ≫ k.inv.hom.iso.hom.hom.curve.hom) hz.symm
        _ = D.sec T' y ≫ (k.hom.hom.iso.hom.hom.curve.hom ≫
              k.inv.hom.iso.hom.hom.curve.hom) := Category.assoc _ _ _
        _ = D.sec T' y := by
              have h := congrArg (fun m => D.sec T' y ≫ m) hkinv
              exact h.trans (Category.comp_id (D.sec T' y))
    obtain ⟨ψ, hψfst⟩ := D.hsecExistsHom T' x' y φf hsecfwd
    let φb : y.fst ⟶ x'.fst := ULift.up (k.hom ≫ d'.inv)
    have hd'inv : d'.hom.hom.iso.hom.hom.curve.hom ≫
        d'.inv.hom.iso.hom.hom.curve.hom = 𝟙 _ := by
      have h := congrArg (fun m => m.hom.iso.hom.hom.curve.hom) d'.hom_inv_id
      rwa [cr_comp, cr_id] at h
    have hsecbwd : D.sec T' y ≫ φb.down.hom.iso.hom.hom.curve.hom = D.sec T' x' := by
      have hcr : (k.hom ≫ d'.inv).hom.iso.hom.hom.curve.hom =
          k.hom.hom.iso.hom.hom.curve.hom ≫ d'.inv.hom.iso.hom.hom.curve.hom :=
        cr_comp k.hom d'.inv
      calc D.sec T' y ≫ φb.down.hom.iso.hom.hom.curve.hom
          = D.sec T' y ≫ (k.hom ≫ d'.inv).hom.iso.hom.hom.curve.hom := rfl
        _ = D.sec T' y ≫ (k.hom.hom.iso.hom.hom.curve.hom ≫
              d'.inv.hom.iso.hom.hom.curve.hom) :=
              congrArg (fun m => D.sec T' y ≫ m) hcr
        _ = (D.sec T' y ≫ k.hom.hom.iso.hom.hom.curve.hom) ≫
              d'.inv.hom.iso.hom.hom.curve.hom := (Category.assoc _ _ _).symm
        _ = D.zOf Y n β p q U b' (s ≫ u) (s ≫ φ) hφ' ≫
              d'.inv.hom.iso.hom.hom.curve.hom :=
              congrArg (fun m => m ≫ d'.inv.hom.iso.hom.hom.curve.hom) hz
        _ = (D.sec T' x' ≫ d'.hom.hom.iso.hom.hom.curve.hom) ≫
              d'.inv.hom.iso.hom.hom.curve.hom :=
              congrArg (fun m => m ≫ d'.inv.hom.iso.hom.hom.curve.hom) hx'.symm
        _ = D.sec T' x' ≫ (d'.hom.hom.iso.hom.hom.curve.hom ≫
              d'.inv.hom.iso.hom.hom.curve.hom) := Category.assoc _ _ _
        _ = D.sec T' x' := by
              have h := congrArg (fun m => D.sec T' x' ≫ m) hd'inv
              exact h.trans (Category.comp_id (D.sec T' x'))
    obtain ⟨ψb, hψbfst⟩ := D.hsecExistsHom T' y x' φb hsecbwd
    have hcomp1 : ψ ≫ ψb = 𝟙 x' := by
      apply D.hsecHomEq T' x' x' (ψ ≫ ψb) (𝟙 x')
      rw [show (ψ ≫ ψb).fst = ψ.fst ≫ ψb.fst from rfl]
      rw [CategoricalPullback.id_fst x']
      rw [hψfst, hψbfst]
      apply ULift.ext
      change (d'.hom ≫ k.inv) ≫ (k.hom ≫ d'.inv) = 𝟙 _
      simp only [Category.assoc]
      rw [← Category.assoc k.inv k.hom d'.inv, k.inv_hom_id, Category.id_comp,
        d'.hom_inv_id]
    have hcomp2 : ψb ≫ ψ = 𝟙 y := by
      apply D.hsecHomEq T' y y (ψb ≫ ψ) (𝟙 y)
      rw [show (ψb ≫ ψ).fst = ψb.fst ≫ ψ.fst from rfl]
      rw [CategoricalPullback.id_fst y]
      rw [hψfst, hψbfst]
      apply ULift.ext
      change (k.hom ≫ d'.inv) ≫ (d'.hom ≫ k.inv) = 𝟙 _
      simp only [Category.assoc]
      rw [← Category.assoc d'.inv d'.hom k.inv, d'.inv_hom_id, Category.id_comp,
        k.hom_inv_id]
    refine ⟨⟨ψ, ψb, hcomp1, hcomp2⟩, ?_⟩
    rw [hψfst]
  exact hψexists

end HodgeAtoms.Stack
