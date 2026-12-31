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
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans.liftStrongTrans_api
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift.catULift_map_api

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Limits Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

/-- Transport of a morphism along an equality of functors. -/
theorem functorMapEqToHomConj {C D : Type*} [Category C] [Category D] {F G : C ⥤ D}
    (h : F = G) {X Y : C} (m : X ⟶ Y) :
    F.map m = eqToHom (congrArg (fun F => F.obj X) h) ≫ G.map m ≫
      eqToHom (congrArg (fun F => F.obj Y) h).symm := by
  cases h
  simp

/-- Any `p.trans q` with `q : Y = X` is definitionally `rfl` (proof irrelevance). -/
private theorem trans_self_eq_rfl {C : Sort*} {X Y : C} (p : X = Y) (q : Y = X) :
    p.trans q = rfl :=
  Subsingleton.elim _ _

set_option backward.isDefEq.respectTransparency false in
/-- The compatibility of the chart point family with the tautological curve point
family over a chart base: the first projection comparison intertwines the two families. -/
theorem tautCurveHw (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    [(degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (U : NodalSchemeChart (X := twoFibreProductStack p q)
      (S := (stableMapDMRealization Y n β).X) (TauCeti.Stack.twoFiberProduct.fst p q))
    (D : TautCurveData Y n β p q U) (b : Scheme.{0})
    (y : CategoricalPullback ((TauCeti.Stack.twoFiberProduct.fst p q).app ⟨op b⟩).toFunctor
      ((U.toBase.app ⟨op b⟩).toFunctor))
    (u : b ⟶ U.base) (hysnd : ULift.up (Discrete.mk u) = y.snd)
    (τ' : (tautologicalCurve Y n β).1.obj ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩)
    (αdown' : (((TauCeti.Stack.twoFiberProduct.fst p q).app ⟨op b⟩).toFunctor.obj
        (ULiftHom.objDown.{1, 0}
          (C := ↑((twoFibreProductStack p q).toSchPseudofunctor.obj ⟨op b⟩))
          (((D.eAbs.app ⟨op b⟩).toFunctor).obj
            (((D.iU.app ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor).obj τ')))) ≅
      (((D.iM.app ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor).obj
        (ULiftHom.objDown.{1, 0}
          (C := ↑((degreeStableMapProperty Y n β).fullsubcategory.obj
            ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩)) τ'.fst)))
    (x'up : ((HodgeAtoms.Nodes.«def».stack_layer.slice_extension.sliceExtension
      (tautologicalCurve Y n β).1).obj ⟨op b⟩))
    (hiUτ' : ((D.iU.app ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor).obj τ' = x'up)
    (counitDown : (ULiftHom.objDown.{1, 0}
        (C := ↑((twoFibreProductStack p q).toSchPseudofunctor.obj ⟨op b⟩))
        (((D.eAbs.app ⟨op b⟩).toFunctor).obj x'up)) ≅ y.fst)
    (isoMtarget : (((D.iM.app ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor).obj τ'.fst) ≅
      ((U.toBase.app ⟨op b⟩).toFunctor).obj y.snd)
    (hisoMtarget : isoMtarget = αdown'.symm ≪≫
      ((TauCeti.Stack.twoFiberProduct.fst p q).app ⟨op b⟩).toFunctor.mapIso
        (ULiftHom.down.mapIso (((D.eAbs.app ⟨op b⟩).toFunctor).mapIso (eqToIso hiUτ'))) ≪≫
      ((TauCeti.Stack.twoFiberProduct.fst p q).app ⟨op b⟩).toFunctor.mapIso counitDown ≪≫ y.iso)
    (isoMpre : (((D.iM.app ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor).obj τ'.fst) ≅
      (((D.iM.app ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor).obj
        (tautCurveΞ Y n β p q U b u)))
    (hisoMpre : isoMpre = isoMtarget ≪≫
      eqToIso (congrArg ((U.toBase.app ⟨op b⟩).toFunctor).obj hysnd).symm ≪≫
      (D.iMIso Y n β p q U b u).symm)
    (h1 : ((D.iM.app ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor).obj τ'.fst =
      (inclFibre (F := (degreeStableMapProperty Y n β).fullsubcategory) b
        (u ≫ tautCurveChartG Y n β p q U)).obj τ'.fst)
    (h2 : ((D.iM.app ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor).obj
        (tautCurveΞ Y n β p q U b u) =
      (inclFibre (F := (degreeStableMapProperty Y n β).fullsubcategory) b
        (u ≫ tautCurveChartG Y n β p q U)).obj (tautCurveΞ Y n β p q U b u))
    (hh1 : h1 = D.hiMobj Y n β p q U (Over.mk (u ≫ tautCurveChartG Y n β p q U)) τ'.fst)
    (hh2 : h2 = D.hiMobj Y n β p q U (Over.mk (u ≫ tautCurveChartG Y n β p q U))
      (tautCurveΞ Y n β p q U b u))
    (isoM : @Iso (↑((degreeStableMapProperty Y n β).fullsubcategory.obj
        ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩)) _ τ'.fst (tautCurveΞ Y n β p q U b u))
    (hisoMinv : (inclFibre (F := (degreeStableMapProperty Y n β).fullsubcategory) b
        (u ≫ tautCurveChartG Y n β p q U)).map isoM.inv =
      eqToHom h2.symm ≫ isoMpre.inv ≫ eqToHom h1)
    (φ' : b ⟶ (tautCurveChartXi Y n β p q U).obj.of.obj.curve.total)
    (hφ'u : φ' ≫ (tautCurveChartXi Y n β p q U).obj.of.obj.curve.toBase = u)
    (ψiso : @Iso (↑((degreeStableMapProperty Y n β).fullsubcategory.obj
        ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩)) _
      (D.xOf Y n β p q U b u φ' hφ'u).fst τ'.fst)
    (hψiso : ψiso = (D.eOfDown Y n β p q U b u φ' hφ'u) ≪≫ isoM.symm)
    (ψfwd : (D.xOf Y n β p q U b u φ' hφ'u) ⟶ τ')
    (hψfwd : ψfwd.fst = (ULiftHom.up.mapIso ψiso).hom)
    (tautIso : (D.xOf Y n β p q U b u φ' hφ'u) ≅ τ')
    (htautIso : tautIso.hom = ψfwd)
    (eL : (D.phiObjOf Y n β p q U b u φ' hφ'u).fst ≅ y.fst)
    (heL : eL = ULiftHom.down.mapIso ((D.eAbs.app ⟨op b⟩).toFunctor.mapIso
        ((D.iU.app ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor.mapIso tautIso)) ≪≫
      ULiftHom.down.mapIso (((D.eAbs.app ⟨op b⟩).toFunctor).mapIso (eqToIso hiUτ')) ≪≫
      counitDown)
    (hαnat : ((TauCeti.Stack.twoFiberProduct.fst p q).app ⟨op b⟩).toFunctor.map
        (ULiftHom.down.map ((D.eAbs.app ⟨op b⟩).toFunctor.map
          ((D.iU.app ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor.map ψfwd))) ≫
      αdown'.hom =
      (D.alphaDownOf Y n β p q U b u φ' hφ'u).hom ≫
        (D.iM.app ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor.map ψiso.hom) :
    ((TauCeti.Stack.twoFiberProduct.fst p q).app ⟨op b⟩).toFunctor.map eL.hom ≫ y.iso.hom =
      (D.phiObjOf Y n β p q U b u φ' hφ'u).iso.hom ≫
        ((U.toBase.app ⟨op b⟩).toFunctor).map
          (@eqToIso _ ((schemeStack U.base).toSchPseudofunctor.obj ⟨op b⟩).str _ _ hysnd).hom := by
    have hiMfun_eq : (D.iM.app ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor =
        inclFibre (F := (degreeStableMapProperty Y n β).fullsubcategory) b
          (u ≫ tautCurveChartG Y n β p q U) := by
      rw [show (D.iM.app ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor =
          (D.iM2.app ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor from by
          rw [eq_of_heq D.hiMheq], D.hiMfun Y n β p q U (Over.mk (u ≫ tautCurveChartG Y n β p q U))]
      rfl
    have hmapM : ∀ {X1 X2 : (degreeStableMapProperty Y n β).fullsubcategory.obj
          ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩} (m : X1 ⟶ X2),
        (D.iM.app ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor.map m =
          eqToHom (D.hiMobj Y n β p q U (Over.mk (u ≫ tautCurveChartG Y n β p q U)) X1) ≫
            (inclFibre (F := (degreeStableMapProperty Y n β).fullsubcategory) b
              (u ≫ tautCurveChartG Y n β p q U)).map m ≫
            eqToHom (D.hiMobj Y n β p q U (Over.mk (u ≫ tautCurveChartG Y n β p q U)) X2).symm :=
      fun m => functorMapEqToHomConj hiMfun_eq m
    have hg : ∀ {X1 X2 : ((HodgeAtoms.Nodes.«def».stack_layer.slice_extension.sliceExtension
        (degreeStableMapProperty Y n β).fullsubcategory).obj ⟨op b⟩)} (h : X1 = X2),
        eqToHom h ≫ eqToHom h.symm = 𝟙 X1 := by
      intro X1 X2 h
      cases h
      simp
    have hg' : ∀ {X1 X2 X3 : ((HodgeAtoms.Nodes.«def».stack_layer.slice_extension.sliceExtension
        (degreeStableMapProperty Y n β).fullsubcategory).obj ⟨op b⟩)} (h : X1 = X2)
        (f : X1 ⟶ X3), eqToHom h ≫ eqToHom h.symm ≫ f = f := by
      intro X1 X2 X3 h f
      cases h
      simp
    have hpm : isoMpre.inv = (D.iMIso Y n β p q U b u).hom ≫
        eqToHom (congrArg ((U.toBase.app ⟨op b⟩).toFunctor).obj hysnd) ≫ isoMtarget.inv := by
      rw [hisoMpre]
      exact (Iso.trans_inv _ _).trans
        ((congrArg (· ≫ isoMtarget.inv) (Iso.trans_inv _ _)).trans (Category.assoc _ _ _))
    have hM : (D.iM.app ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor.map ψiso.hom ≫
          isoMtarget.hom =
        (D.iM.app ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor.map
          (D.eOfDown Y n β p q U b u φ' hφ'u).hom ≫
          (D.iMIso Y n β p q U b u).hom ≫
          eqToHom (congrArg ((U.toBase.app ⟨op b⟩).toFunctor).obj hysnd) := by
      calc (D.iM.app ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor.map ψiso.hom ≫
            isoMtarget.hom
          = (D.iM.app ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor.map
              (D.eOfDown Y n β p q U b u φ' hφ'u).hom ≫
            (D.iM.app ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor.map isoM.inv ≫
            isoMtarget.hom := by
            rw [hψiso, Iso.trans_hom (D.eOfDown Y n β p q U b u φ' hφ'u) isoM.symm,
              show isoM.symm.hom = isoM.inv from rfl]
            exact (congrArg (· ≫ isoMtarget.hom) (CategoryTheory.Functor.map_comp _ _ _)).trans
              (Category.assoc _ _ _)
        _ = (D.iM.app ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor.map
              (D.eOfDown Y n β p q U b u φ' hφ'u).hom ≫
            (eqToHom (D.hiMobj Y n β p q U (Over.mk (u ≫ tautCurveChartG Y n β p q U))
              (tautCurveΞ Y n β p q U b u)) ≫
            (inclFibre (F := (degreeStableMapProperty Y n β).fullsubcategory) b
              (u ≫ tautCurveChartG Y n β p q U)).map isoM.inv ≫
            eqToHom (D.hiMobj Y n β p q U (Over.mk (u ≫ tautCurveChartG Y n β p q U)) τ'.fst).symm) ≫
            isoMtarget.hom := by
            rw [hmapM isoM.inv]
        _ = (D.iM.app ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor.map
              (D.eOfDown Y n β p q U b u φ' hφ'u).hom ≫
            eqToHom (D.hiMobj Y n β p q U (Over.mk (u ≫ tautCurveChartG Y n β p q U))
              (tautCurveΞ Y n β p q U b u)) ≫
            (eqToHom h2.symm ≫ isoMpre.inv ≫ eqToHom h1) ≫
            eqToHom (D.hiMobj Y n β p q U (Over.mk (u ≫ tautCurveChartG Y n β p q U)) τ'.fst).symm ≫
            isoMtarget.hom := by
            rw [hisoMinv]
            simp only [Category.assoc]
        _ = (D.iM.app ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor.map
              (D.eOfDown Y n β p q U b u φ' hφ'u).hom ≫ isoMpre.inv ≫ isoMtarget.hom := by
            rw [hh2, hh1]
            simp only [Category.assoc, hg', Category.comp_id, Category.id_comp]
        _ = (D.iM.app ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor.map
              (D.eOfDown Y n β p q U b u φ' hφ'u).hom ≫
            (D.iMIso Y n β p q U b u).hom ≫
            eqToHom (congrArg ((U.toBase.app ⟨op b⟩).toFunctor).obj hysnd) ≫
            isoMtarget.inv ≫ isoMtarget.hom := by
            rw [hpm, Category.assoc, Category.assoc]
        _ = (D.iM.app ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor.map
              (D.eOfDown Y n β p q U b u φ' hφ'u).hom ≫
            (D.iMIso Y n β p q U b u).hom ≫
            eqToHom (congrArg ((U.toBase.app ⟨op b⟩).toFunctor).obj hysnd) := by
            simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hmid : ((TauCeti.Stack.twoFiberProduct.fst p q).app ⟨op b⟩).toFunctor.map
          (ULiftHom.down.mapIso (((D.eAbs.app ⟨op b⟩).toFunctor).mapIso (eqToIso hiUτ'))).hom ≫
        ((TauCeti.Stack.twoFiberProduct.fst p q).app ⟨op b⟩).toFunctor.map counitDown.hom ≫
        y.iso.hom =
        αdown'.hom ≫ isoMtarget.hom := by
      rw [hisoMtarget]
      simp only [CategoryTheory.Iso.trans_hom, CategoryTheory.Iso.symm_hom, Functor.mapIso_hom,
        ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    calc ((TauCeti.Stack.twoFiberProduct.fst p q).app ⟨op b⟩).toFunctor.map eL.hom ≫ y.iso.hom
        = ((TauCeti.Stack.twoFiberProduct.fst p q).app ⟨op b⟩).toFunctor.map
            (ULiftHom.down.map ((D.eAbs.app ⟨op b⟩).toFunctor.map
              ((D.iU.app ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor.map ψfwd))) ≫
          ((TauCeti.Stack.twoFiberProduct.fst p q).app ⟨op b⟩).toFunctor.map
            (ULiftHom.down.mapIso (((D.eAbs.app ⟨op b⟩).toFunctor).mapIso (eqToIso hiUτ'))).hom ≫
          ((TauCeti.Stack.twoFiberProduct.fst p q).app ⟨op b⟩).toFunctor.map counitDown.hom ≫
          y.iso.hom := by
          rw [heL]
          simp only [Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp, ULiftHom.down_map,
            Category.assoc, htautIso]
      _ = ((TauCeti.Stack.twoFiberProduct.fst p q).app ⟨op b⟩).toFunctor.map
            (ULiftHom.down.map ((D.eAbs.app ⟨op b⟩).toFunctor.map
              ((D.iU.app ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor.map ψfwd))) ≫
          (αdown'.hom ≫ isoMtarget.hom) := by
          rw [← hmid]
      _ = (D.alphaDownOf Y n β p q U b u φ' hφ'u).hom ≫
            ((D.iM.app ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor.map ψiso.hom ≫
            isoMtarget.hom) := by
          rw [← Category.assoc, hαnat, Category.assoc]
      _ = (D.alphaDownOf Y n β p q U b u φ' hφ'u).hom ≫
            (D.iM.app ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor.map
              (D.eOfDown Y n β p q U b u φ' hφ'u).hom ≫
            (D.iMIso Y n β p q U b u).hom ≫
            eqToHom (congrArg ((U.toBase.app ⟨op b⟩).toFunctor).obj hysnd) := by
          rw [hM]
      _ = (D.phiObjOf Y n β p q U b u φ' hφ'u).iso.hom ≫
            ((U.toBase.app ⟨op b⟩).toFunctor).map
              (@eqToIso _ ((schemeStack U.base).toSchPseudofunctor.obj ⟨op b⟩).str _ _ hysnd).hom := by
          simp only [TautCurveData.phiObjOf, CategoryTheory.Iso.trans_hom, Functor.mapIso_hom,
            CategoryTheory.eqToHom_map, CategoryTheory.eqToIso, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the projection comparison α at a tautological-curve morphism,
lowered to the unlifted category. -/
theorem tautCurveAlphaNat (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    [(degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (U : NodalSchemeChart (X := twoFibreProductStack p q)
      (S := (stableMapDMRealization Y n β).X) (TauCeti.Stack.twoFiberProduct.fst p q))
    (D : TautCurveData Y n β p q U) (b : Scheme.{0}) (u : b ⟶ U.base)
    (φ' : b ⟶ (tautCurveChartXi Y n β p q U).obj.of.obj.curve.total)
    (hφ'u : φ' ≫ (tautCurveChartXi Y n β p q U).obj.of.obj.curve.toBase = u)
    (τ' : (tautologicalCurve Y n β).1.obj ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩)
    (αdown' : (((TauCeti.Stack.twoFiberProduct.fst p q).app ⟨op b⟩).toFunctor.obj
        (ULiftHom.objDown.{1, 0}
          (C := ↑((twoFibreProductStack p q).toSchPseudofunctor.obj ⟨op b⟩))
          (((D.eAbs.app ⟨op b⟩).toFunctor).obj
            (((D.iU.app ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor).obj τ')))) ≅
      (((D.iM.app ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor).obj
        (ULiftHom.objDown.{1, 0}
          (C := ↑((degreeStableMapProperty Y n β).fullsubcategory.obj
            ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩)) τ'.fst)))
    (hαdown' : αdown' = alphaDownComp
      (F := ((D.iU ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft
        (D.eAbs ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst p q))).app
          ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor)
      (G := (((tautologicalCurve Y n β).2 ≫ liftStrongTrans.{1} D.iM).app
          ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor)
      (B := ↑((stableMapDMRealization Y n β).X.toSchPseudofunctor.obj ⟨op b⟩))
      (Cat.Hom.toNatIso (D.α ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩)) τ')
    (ψfwd : (D.xOf Y n β p q U b u φ' hφ'u) ⟶ τ')
    (ψiso : @Iso (↑((degreeStableMapProperty Y n β).fullsubcategory.obj
        ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩)) _
      (D.xOf Y n β p q U b u φ' hφ'u).fst τ'.fst)
    (hψfwd : ψfwd.fst = (ULiftHom.up.mapIso ψiso).hom) :
    ((TauCeti.Stack.twoFiberProduct.fst p q).app ⟨op b⟩).toFunctor.map
        (ULiftHom.down.map ((D.eAbs.app ⟨op b⟩).toFunctor.map
          ((D.iU.app ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor.map ψfwd))) ≫
      αdown'.hom =
      (D.alphaDownOf Y n β p q U b u φ' hφ'u).hom ≫
        (D.iM.app ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor.map ψiso.hom := by
    have h := congrArg ULiftHom.down.map
      ((Cat.Hom.toNatIso (D.α ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩)).hom.naturality ψfwd)
    calc ((TauCeti.Stack.twoFiberProduct.fst p q).app ⟨op b⟩).toFunctor.map
          (ULiftHom.down.map ((D.eAbs.app ⟨op b⟩).toFunctor.map
            ((D.iU.app ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor.map ψfwd))) ≫
        αdown'.hom
        = ULiftHom.down.map
          ((((D.iU ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft
              (D.eAbs ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst p q))).app
                ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor.map ψfwd) ≫
            (Cat.Hom.toNatIso (D.α ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩)).hom.app τ') := by
          rw [Functor.map_comp]
          congr 1 <;> simp only [CategoryTheory.Pseudofunctor.StrongTrans.comp_app,
              CategoryTheory.Pseudofunctor.whiskerLeft, liftStrongTrans_app, catULift_map_map,
              Functor.map_comp, ULiftHom.down_map, ULiftHom.up_map_down, alphaDownComp,
              Cat.Hom.toNatIso, CategoryTheory.Functor.mapIso_hom, hαdown'] <;> rfl
      _ = ULiftHom.down.map
          ((Cat.Hom.toNatIso (D.α ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩)).hom.app
            (D.xOf Y n β p q U b u φ' hφ'u) ≫
            (((tautologicalCurve Y n β).2 ≫ liftStrongTrans.{1} D.iM).app
              ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor.map ψfwd) := h
      _ = (D.alphaDownOf Y n β p q U b u φ' hφ'u).hom ≫
          (D.iM.app ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor.map ψiso.hom := by
          rw [Functor.map_comp]
          congr 1
          · exact congrArg (D.iM.app ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor.map (congrArg (fun m => m.down) hψfwd)
set_option backward.isDefEq.respectTransparency false in
/-- The comparison isoMpre, the stable-map iso, and the section map φ' for a pulled-back
chart point, with their defining equations. -/
theorem tautCurveIsoM (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    [(degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (U : NodalSchemeChart (X := twoFibreProductStack p q)
      (S := (stableMapDMRealization Y n β).X) (TauCeti.Stack.twoFiberProduct.fst p q))
    (D : TautCurveData Y n β p q U) (b : Scheme.{0})
    (y : CategoricalPullback ((TauCeti.Stack.twoFiberProduct.fst p q).app ⟨op b⟩).toFunctor
      ((U.toBase.app ⟨op b⟩).toFunctor))
    (u : b ⟶ U.base) (hysnd : ULift.up (Discrete.mk u) = y.snd)
    (τ' : (tautologicalCurve Y n β).1.obj ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩)
    (αdown' : (((TauCeti.Stack.twoFiberProduct.fst p q).app ⟨op b⟩).toFunctor.obj
        (ULiftHom.objDown.{1, 0}
          (C := ↑((twoFibreProductStack p q).toSchPseudofunctor.obj ⟨op b⟩))
          (((D.eAbs.app ⟨op b⟩).toFunctor).obj
            (((D.iU.app ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor).obj τ')))) ≅
      (((D.iM.app ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor).obj
        (ULiftHom.objDown.{1, 0}
          (C := ↑((degreeStableMapProperty Y n β).fullsubcategory.obj
            ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩)) τ'.fst)))
    (x'up : ((HodgeAtoms.Nodes.«def».stack_layer.slice_extension.sliceExtension
      (tautologicalCurve Y n β).1).obj ⟨op b⟩))
    (hiUτ' : ((D.iU.app ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor).obj τ' = x'up)
    (counitDown : (ULiftHom.objDown.{1, 0}
        (C := ↑((twoFibreProductStack p q).toSchPseudofunctor.obj ⟨op b⟩))
        (((D.eAbs.app ⟨op b⟩).toFunctor).obj x'up)) ≅ y.fst)
    (isoMtarget : (((D.iM.app ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor).obj τ'.fst) ≅
      ((U.toBase.app ⟨op b⟩).toFunctor).obj y.snd)
    (hisoMtarget : isoMtarget = αdown'.symm ≪≫
      ((TauCeti.Stack.twoFiberProduct.fst p q).app ⟨op b⟩).toFunctor.mapIso
        (ULiftHom.down.mapIso (((D.eAbs.app ⟨op b⟩).toFunctor).mapIso (eqToIso hiUτ'))) ≪≫
      ((TauCeti.Stack.twoFiberProduct.fst p q).app ⟨op b⟩).toFunctor.mapIso counitDown ≪≫ y.iso) :
    ∃ (isoMpre : (((D.iM.app ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor).obj τ'.fst) ≅
        (((D.iM.app ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor).obj
          (tautCurveΞ Y n β p q U b u)))
      (isoM : @Iso (↑((degreeStableMapProperty Y n β).fullsubcategory.obj
          ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩)) _ τ'.fst (tautCurveΞ Y n β p q U b u))
      (φ' : b ⟶ (tautCurveChartXi Y n β p q U).obj.of.obj.curve.total),
      isoMpre = isoMtarget ≪≫ eqToIso (congrArg ((U.toBase.app ⟨op b⟩).toFunctor).obj hysnd).symm ≪≫ (D.iMIso Y n β p q U b u).symm ∧
      (inclFibre (F := (degreeStableMapProperty Y n β).fullsubcategory) b
          (u ≫ tautCurveChartG Y n β p q U)).map isoM.inv =
        eqToHom (D.hiMobj Y n β p q U (Over.mk (u ≫ tautCurveChartG Y n β p q U))
          (tautCurveΞ Y n β p q U b u)).symm ≫ isoMpre.inv ≫
        eqToHom (D.hiMobj Y n β p q U (Over.mk (u ≫ tautCurveChartG Y n β p q U)) τ'.fst) ∧
      φ' = D.sec (Over.mk (u ≫ tautCurveChartG Y n β p q U)) τ' ≫
        isoM.hom.hom.iso.hom.hom.curve.hom ≫
        pullback.fst (tautCurveChartXi Y n β p q U).obj.of.obj.curve.toBase u ∧
      φ' ≫ (tautCurveChartXi Y n β p q U).obj.of.obj.curve.toBase = u := by
  let isoMpre : (((D.iM.app ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor).obj τ'.fst) ≅
      (((D.iM.app ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor).obj
        (tautCurveΞ Y n β p q U b u)) :=
    isoMtarget ≪≫ eqToIso (congrArg ((U.toBase.app ⟨op b⟩).toFunctor).obj hysnd).symm ≪≫
      (D.iMIso Y n β p q U b u).symm
  have h1 : ((D.iM.app ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor).obj τ'.fst =
      (inclFibre (F := (degreeStableMapProperty Y n β).fullsubcategory) b
        (u ≫ tautCurveChartG Y n β p q U)).obj τ'.fst :=
    D.hiMobj Y n β p q U (Over.mk (u ≫ tautCurveChartG Y n β p q U)) τ'.fst
  have h2 : ((D.iM.app ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor).obj
        (tautCurveΞ Y n β p q U b u) =
      (inclFibre (F := (degreeStableMapProperty Y n β).fullsubcategory) b
        (u ≫ tautCurveChartG Y n β p q U)).obj (tautCurveΞ Y n β p q U b u) :=
    D.hiMobj Y n β p q U (Over.mk (u ≫ tautCurveChartG Y n β p q U)) _
  obtain ⟨isoMhom, hisoMhom⟩ :=
    (inclFibre_full (F := (degreeStableMapProperty Y n β).fullsubcategory) b
      (u ≫ tautCurveChartG Y n β p q U)).map_surjective
      (eqToHom h1.symm ≫ isoMpre.hom ≫ eqToHom h2)
  obtain ⟨isoMinv, hisoMinv⟩ :=
    (inclFibre_full (F := (degreeStableMapProperty Y n β).fullsubcategory) b
      (u ≫ tautCurveChartG Y n β p q U)).map_surjective
      (eqToHom h2.symm ≫ isoMpre.inv ≫ eqToHom h1)
  let isoM : @Iso (↑((degreeStableMapProperty Y n β).fullsubcategory.obj
      ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩)) _ τ'.fst
      (tautCurveΞ Y n β p q U b u) :=
    ⟨isoMhom, isoMinv,
     by
       apply (inclFibre_faithful (F := (degreeStableMapProperty Y n β).fullsubcategory) b
         (u ≫ tautCurveChartG Y n β p q U)).map_injective
       simp [hisoMhom, hisoMinv],
     by
       apply (inclFibre_faithful (F := (degreeStableMapProperty Y n β).fullsubcategory) b
         (u ≫ tautCurveChartG Y n β p q U)).map_injective
       simp [hisoMhom, hisoMinv]⟩
  let φ' : b ⟶ (tautCurveChartXi Y n β p q U).obj.of.obj.curve.total :=
    D.sec (Over.mk (u ≫ tautCurveChartG Y n β p q U)) τ' ≫
      isoM.hom.hom.iso.hom.hom.curve.hom ≫
      pullback.fst (tautCurveChartXi Y n β p q U).obj.of.obj.curve.toBase u
  have hφ'u : φ' ≫ (tautCurveChartXi Y n β p q U).obj.of.obj.curve.toBase = u := by
    have hc : isoM.hom.hom.iso.hom.hom.curve.hom ≫
        (tautCurveΞ Y n β p q U b u).obj.of.obj.curve.toBase =
        τ'.fst.obj.of.obj.curve.toBase :=
      isoM.hom.hom.iso.hom.hom.curve.hom_comp_toBase
    rw [show (tautCurveΞ Y n β p q U b u).obj.of.obj.curve.toBase =
        pullback.snd (tautCurveChartXi Y n β p q U).obj.of.obj.curve.toBase u from rfl] at hc
    show D.sec (Over.mk (u ≫ tautCurveChartG Y n β p q U)) τ' ≫
        isoM.hom.hom.iso.hom.hom.curve.hom ≫
        pullback.fst (tautCurveChartXi Y n β p q U).obj.of.obj.curve.toBase u ≫
        (tautCurveChartXi Y n β p q U).obj.of.obj.curve.toBase = u
    rw [pullback.condition,
      ← Category.assoc (isoM.hom.hom.iso.hom.hom.curve.hom)
        (pullback.snd (tautCurveChartXi Y n β p q U).obj.of.obj.curve.toBase u) u, hc,
      ← Category.assoc (D.sec (Over.mk (u ≫ tautCurveChartG Y n β p q U)) τ')
        τ'.fst.obj.of.obj.curve.toBase u, D.hsecBase, Category.id_comp]
  exact ⟨isoMpre, isoM, φ', rfl, hisoMinv, rfl, hφ'u⟩

set_option backward.isDefEq.respectTransparency false in
/-- Surjectivity of the tautological-curve point family: every point of the fibre of the
first projection over the chart base comes from a map into the chart family curve. -/
theorem tautCurvePhiObjOf_surj (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    [(degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (U : NodalSchemeChart (X := twoFibreProductStack p q)
      (S := (stableMapDMRealization Y n β).X) (TauCeti.Stack.twoFiberProduct.fst p q))
    (D : TautCurveData Y n β p q U) (b : Scheme.{0})
    (y : CategoricalPullback ((TauCeti.Stack.twoFiberProduct.fst p q).app ⟨op b⟩).toFunctor
      ((U.toBase.app ⟨op b⟩).toFunctor)) :
    ∃ φ : b ⟶ (tautCurveChartXi Y n β p q U).obj.of.obj.curve.total,
      Nonempty (D.phiObjOf Y n β p q U b
        (φ ≫ (tautCurveChartXi Y n β p q U).obj.of.obj.curve.toBase) φ rfl ≅ y) := by
  haveI : ∀ a, (D.eAbs.app a).toFunctor.IsEquivalence := fun a => D.heAbs a.as.unop
  let u : b ⟶ U.base := schemeStackObj y.snd
  let E := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence D.eAbs
  let x'up := ((E.inv.app ⟨op b⟩).toFunctor).obj (ULiftHom.objUp.{1, 0} y.fst)
  obtain ⟨g', hg'def⟩ : ∃ g' : b ⟶ Spec (.of ℂ),
      HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension.g x'up = g' := ⟨_, rfl⟩
  obtain ⟨τ', hτ'⟩ : ∃ τ' : (tautologicalCurve Y n β).1.obj ⟨op (Over.mk g')⟩,
      (inclFibre (F := (tautologicalCurve Y n β).1) b g').obj τ' = x'up :=
    ⟨hg'def ▸ ((HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension.base_eq x'up).symm ▸
      x'up.1.fiber),
     HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension.mk_eta' x'up hg'def⟩
  let αdown' : (((TauCeti.Stack.twoFiberProduct.fst p q).app ⟨op b⟩).toFunctor.obj
        (ULiftHom.objDown.{1, 0}
          (C := ↑((twoFibreProductStack p q).toSchPseudofunctor.obj ⟨op b⟩))
          (((D.eAbs.app ⟨op b⟩).toFunctor).obj
          (((D.iU.app ⟨op (Over.mk g')⟩).toFunctor).obj τ')))) ≅
      (((D.iM.app ⟨op (Over.mk g')⟩).toFunctor).obj
        (ULiftHom.objDown.{1, 0}
          (C := ↑((degreeStableMapProperty Y n β).fullsubcategory.obj
            ⟨op (Over.mk g')⟩)) τ'.fst)) :=
    alphaDownComp
      (F := ((D.iU ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft
        (D.eAbs ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst p q))).app
          ⟨op (Over.mk g')⟩).toFunctor)
      (G := (((tautologicalCurve Y n β).2 ≫ liftStrongTrans.{1} D.iM).app
          ⟨op (Over.mk g')⟩).toFunctor)
      (B := ↑((stableMapDMRealization Y n β).X.toSchPseudofunctor.obj ⟨op b⟩))
      (Cat.Hom.toNatIso (D.α ⟨op (Over.mk g')⟩)) τ'
  have hiUτ' : ((D.iU.app ⟨op (Over.mk g')⟩).toFunctor).obj τ' = x'up :=
    (D.hiUobj Y n β p q U (Over.mk g') τ').trans hτ'
  let counitDown : (ULiftHom.objDown.{1, 0}
        (C := ↑((twoFibreProductStack p q).toSchPseudofunctor.obj ⟨op b⟩))
        (((D.eAbs.app ⟨op b⟩).toFunctor).obj x'up)) ≅ y.fst :=
    ULiftHom.down.mapIso
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp E.counit ⟨op b⟩)).app
        (ULiftHom.objUp.{1, 0} y.fst))
  have hysnd : ULift.up (Discrete.mk u) = y.snd := rfl
  let isoMtarget : (((D.iM.app ⟨op (Over.mk g')⟩).toFunctor).obj τ'.fst) ≅
      ((U.toBase.app ⟨op b⟩).toFunctor).obj y.snd :=
    αdown'.symm ≪≫
      ((TauCeti.Stack.twoFiberProduct.fst p q).app ⟨op b⟩).toFunctor.mapIso
        (ULiftHom.down.mapIso (((D.eAbs.app ⟨op b⟩).toFunctor).mapIso (eqToIso hiUτ'))) ≪≫
      ((TauCeti.Stack.twoFiberProduct.fst p q).app ⟨op b⟩).toFunctor.mapIso counitDown ≪≫
      y.iso
  have hg'eq : g' = u ≫ tautCurveChartG Y n β p q U := by
    have h1 : HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension.g
        (((D.iM.app ⟨op (Over.mk g')⟩).toFunctor).obj τ'.fst) = g' :=
      (congrArg HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension.g
        (D.hiMobj Y n β p q U (Over.mk g') τ'.fst)).trans rfl
    have h2 : HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension.g
        (((U.toBase.app ⟨op b⟩).toFunctor).obj y.snd) = u ≫ tautCurveChartG Y n β p q U := by
      have h21 : HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension.g
          (((stableMapDMRealization Y n β).X.toSchPseudofunctor.map
            u.op.toLoc).toFunctor.obj (tautCurveChartPt Y n β p q U)) =
          u ≫ tautCurveChartG Y n β p q U :=
        (congrArg HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension.g
          (tautCurvePullChartPt Y n β p q U b u).symm).trans
          (HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension.pullObj_g u
            (tautCurveChartPt Y n β p q U))
      have h22 := HodgeAtoms.Stack.SliceExtension.g_eq_of_hom
        (F := (degreeStableMapProperty Y n β).fullsubcategory) (D.natIsoU Y n β p q U b u).hom
      exact h22.symm.trans h21
    have h3 := HodgeAtoms.Stack.SliceExtension.g_eq_of_hom
      (F := (degreeStableMapProperty Y n β).fullsubcategory) isoMtarget.hom
    exact h1.symm.trans (h3.trans h2)
  subst hg'eq
  obtain ⟨isoMpre, isoM, φ', hisoMpre, hisoMinv, hφ'eq, hφ'u⟩ :=
    tautCurveIsoM Y n β p q U D b y u hysnd τ' αdown' x'up hiUτ' counitDown isoMtarget rfl
  have h1 : ((D.iM.app ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor).obj τ'.fst =
      (inclFibre (F := (degreeStableMapProperty Y n β).fullsubcategory) b
        (u ≫ tautCurveChartG Y n β p q U)).obj τ'.fst :=
    D.hiMobj Y n β p q U (Over.mk (u ≫ tautCurveChartG Y n β p q U)) τ'.fst
  have h2 : ((D.iM.app ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor).obj
        (tautCurveΞ Y n β p q U b u) =
      (inclFibre (F := (degreeStableMapProperty Y n β).fullsubcategory) b
        (u ≫ tautCurveChartG Y n β p q U)).obj (tautCurveΞ Y n β p q U b u) :=
    D.hiMobj Y n β p q U (Over.mk (u ≫ tautCurveChartG Y n β p q U)) _
  let ψiso : @Iso (↑((degreeStableMapProperty Y n β).fullsubcategory.obj
      ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩)) _
      (D.xOf Y n β p q U b u φ' hφ'u).fst τ'.fst :=
    (D.eOfDown Y n β p q U b u φ' hφ'u) ≪≫ isoM.symm
  have hcc : isoM.inv.hom.iso.hom.hom.curve.hom ≫
      isoM.hom.hom.iso.hom.hom.curve.hom = 𝟙 _ := by
    have h := congrArg (fun m => m.hom.iso.hom.hom.curve.hom) isoM.inv_hom_id
    rw [ObjectProperty.FullSubcategory.comp_hom, MarkedMapPrestack.crv_comp] at h
    exact h
  have hcc2 : isoM.hom.hom.iso.hom.hom.curve.hom ≫
      isoM.inv.hom.iso.hom.hom.curve.hom = 𝟙 _ := by
    have h := congrArg (fun m => m.hom.iso.hom.hom.curve.hom) isoM.hom_inv_id
    rw [ObjectProperty.FullSubcategory.comp_hom, MarkedMapPrestack.crv_comp] at h
    exact h
  have hψcurve : ψiso.hom.hom.iso.hom.hom.curve.hom =
      (D.eOfDown Y n β p q U b u φ' hφ'u).hom.hom.iso.hom.hom.curve.hom ≫
        isoM.inv.hom.iso.hom.hom.curve.hom := by
    show ((D.eOfDown Y n β p q U b u φ' hφ'u).hom ≫ isoM.inv).hom.iso.hom.hom.curve.hom =
      (D.eOfDown Y n β p q U b u φ' hφ'u).hom.hom.iso.hom.hom.curve.hom ≫
        isoM.inv.hom.iso.hom.hom.curve.hom
    rw [ObjectProperty.FullSubcategory.comp_hom, MarkedMapPrestack.crv_comp]
  have hsecEq : D.sec (Over.mk (u ≫ tautCurveChartG Y n β p q U))
        (D.xOf Y n β p q U b u φ' hφ'u) ≫
      (ULiftHom.up.mapIso ψiso : (D.xOf Y n β p q U b u φ' hφ'u).fst ≅ τ'.fst).hom.down.hom.iso.hom.hom.curve.hom =
      D.sec (Over.mk (u ≫ tautCurveChartG Y n β p q U)) τ' := by
    haveI : IsIso isoM.hom.hom.iso.hom.hom.curve.hom :=
      ⟨⟨isoM.inv.hom.iso.hom.hom.curve.hom, hcc2, hcc⟩⟩
    apply (cancel_mono isoM.hom.hom.iso.hom.hom.curve.hom).mp
    have hc : isoM.hom.hom.iso.hom.hom.curve.hom ≫
        (tautCurveΞ Y n β p q U b u).obj.of.obj.curve.toBase =
        τ'.fst.obj.of.obj.curve.toBase :=
      isoM.hom.hom.iso.hom.hom.curve.hom_comp_toBase
    apply (tautCurveHrOf Y n β p q U b u).hom_ext
    · show (D.sec (Over.mk (u ≫ tautCurveChartG Y n β p q U))
          (D.xOf Y n β p q U b u φ' hφ'u) ≫
        (ULiftHom.up.mapIso ψiso : (D.xOf Y n β p q U b u φ' hφ'u).fst ≅ τ'.fst).hom.down.hom.iso.hom.hom.curve.hom ≫
        isoM.hom.hom.iso.hom.hom.curve.hom) ≫ tautCurveR Y n β p q U b u =
        (D.sec (Over.mk (u ≫ tautCurveChartG Y n β p q U)) τ' ≫
          isoM.hom.hom.iso.hom.hom.curve.hom) ≫ tautCurveR Y n β p q U b u
      simp only [Functor.mapIso_hom, ULiftHom.up_map_down, Category.assoc]
      rw [← Category.assoc (ψiso.hom.hom.iso.hom.hom.curve.hom)
          isoM.hom.hom.iso.hom.hom.curve.hom (tautCurveR Y n β p q U b u), hψcurve,
        Category.assoc (D.eOfDown Y n β p q U b u φ' hφ'u).hom.hom.iso.hom.hom.curve.hom
          isoM.inv.hom.iso.hom.hom.curve.hom isoM.hom.hom.iso.hom.hom.curve.hom, hcc,
        Category.comp_id, ← Category.assoc, D.hxOf Y n β p q U b u φ' hφ'u,
        D.hzOf_fst Y n β p q U b u φ' hφ'u]
      exact hφ'eq
    · show (D.sec (Over.mk (u ≫ tautCurveChartG Y n β p q U))
          (D.xOf Y n β p q U b u φ' hφ'u) ≫
        (ULiftHom.up.mapIso ψiso : (D.xOf Y n β p q U b u φ' hφ'u).fst ≅ τ'.fst).hom.down.hom.iso.hom.hom.curve.hom ≫
        isoM.hom.hom.iso.hom.hom.curve.hom) ≫
        (tautCurveΞ Y n β p q U b u).obj.of.obj.curve.toBase =
        (D.sec (Over.mk (u ≫ tautCurveChartG Y n β p q U)) τ' ≫
          isoM.hom.hom.iso.hom.hom.curve.hom) ≫
          (tautCurveΞ Y n β p q U b u).obj.of.obj.curve.toBase
      simp only [Functor.mapIso_hom, ULiftHom.up_map_down, Category.assoc]
      rw [← Category.assoc (ψiso.hom.hom.iso.hom.hom.curve.hom)
          isoM.hom.hom.iso.hom.hom.curve.hom
          (tautCurveΞ Y n β p q U b u).obj.of.obj.curve.toBase, hψcurve,
        Category.assoc (D.eOfDown Y n β p q U b u φ' hφ'u).hom.hom.iso.hom.hom.curve.hom
          isoM.inv.hom.iso.hom.hom.curve.hom isoM.hom.hom.iso.hom.hom.curve.hom, hcc,
        Category.comp_id, ← Category.assoc, D.hxOf Y n β p q U b u φ' hφ'u,
        D.hzOf_base Y n β p q U b u φ' hφ'u, hc,
        D.hsecBase (Over.mk (u ≫ tautCurveChartG Y n β p q U)) τ']
      try rfl
  have hsecEq2 : D.sec (Over.mk (u ≫ tautCurveChartG Y n β p q U)) τ' ≫
      (ULiftHom.up.mapIso (isoM ≪≫ (D.eOfDown Y n β p q U b u φ' hφ'u).symm) : τ'.fst ≅ (D.xOf Y n β p q U b u φ' hφ'u).fst).hom.down.hom.iso.hom.hom.curve.hom =
      D.sec (Over.mk (u ≫ tautCurveChartG Y n β p q U)) (D.xOf Y n β p q U b u φ' hφ'u) := by
    have hψinvcurve : (ULiftHom.up.mapIso
          (isoM ≪≫ (D.eOfDown Y n β p q U b u φ' hφ'u).symm) :
            τ'.fst ≅ (D.xOf Y n β p q U b u φ' hφ'u).fst).hom.down.hom.iso.hom.hom.curve.hom =
        isoM.hom.hom.iso.hom.hom.curve.hom ≫
          (D.eOfDown Y n β p q U b u φ' hφ'u).inv.hom.iso.hom.hom.curve.hom := by
      show ((isoM.hom ≫ (D.eOfDown Y n β p q U b u φ' hφ'u).inv).hom.iso.hom.hom.curve.hom) =
        isoM.hom.hom.iso.hom.hom.curve.hom ≫
          (D.eOfDown Y n β p q U b u φ' hφ'u).inv.hom.iso.hom.hom.curve.hom
      rw [ObjectProperty.FullSubcategory.comp_hom, MarkedMapPrestack.crv_comp]
    have hecc : (D.eOfDown Y n β p q U b u φ' hφ'u).hom.hom.iso.hom.hom.curve.hom ≫
        (D.eOfDown Y n β p q U b u φ' hφ'u).inv.hom.iso.hom.hom.curve.hom = 𝟙 _ := by
      have h := congrArg (fun m => m.hom.iso.hom.hom.curve.hom)
        (D.eOfDown Y n β p q U b u φ' hφ'u).hom_inv_id
      rw [ObjectProperty.FullSubcategory.comp_hom, MarkedMapPrestack.crv_comp] at h
      exact h
    calc D.sec (Over.mk (u ≫ tautCurveChartG Y n β p q U)) τ' ≫
          (ULiftHom.up.mapIso (isoM ≪≫ (D.eOfDown Y n β p q U b u φ' hφ'u).symm) : τ'.fst ≅ (D.xOf Y n β p q U b u φ' hφ'u).fst).hom.down.hom.iso.hom.hom.curve.hom
        = (D.sec (Over.mk (u ≫ tautCurveChartG Y n β p q U))
            (D.xOf Y n β p q U b u φ' hφ'u) ≫
          (ULiftHom.up.mapIso ψiso : (D.xOf Y n β p q U b u φ' hφ'u).fst ≅ τ'.fst).hom.down.hom.iso.hom.hom.curve.hom) ≫
          (ULiftHom.up.mapIso (isoM ≪≫ (D.eOfDown Y n β p q U b u φ' hφ'u).symm) : τ'.fst ≅ (D.xOf Y n β p q U b u φ' hφ'u).fst).hom.down.hom.iso.hom.hom.curve.hom := by
          rw [hsecEq]
      _ = D.sec (Over.mk (u ≫ tautCurveChartG Y n β p q U))
            (D.xOf Y n β p q U b u φ' hφ'u) ≫
          ((ULiftHom.up.mapIso ψiso : (D.xOf Y n β p q U b u φ' hφ'u).fst ≅ τ'.fst).hom.down.hom.iso.hom.hom.curve.hom ≫
            (ULiftHom.up.mapIso (isoM ≪≫ (D.eOfDown Y n β p q U b u φ' hφ'u).symm) : τ'.fst ≅ (D.xOf Y n β p q U b u φ' hφ'u).fst).hom.down.hom.iso.hom.hom.curve.hom) := by
          rw [Category.assoc]
      _ = D.sec (Over.mk (u ≫ tautCurveChartG Y n β p q U))
            (D.xOf Y n β p q U b u φ' hφ'u) := by
          rw [show (ULiftHom.up.mapIso ψiso : (D.xOf Y n β p q U b u φ' hφ'u).fst ≅ τ'.fst).hom.down.hom.iso.hom.hom.curve.hom =
              ψiso.hom.hom.iso.hom.hom.curve.hom from rfl, hψcurve, hψinvcurve]
          simp only [Category.assoc]
          rw [← Category.assoc isoM.inv.hom.iso.hom.hom.curve.hom
              isoM.hom.hom.iso.hom.hom.curve.hom
              (D.eOfDown Y n β p q U b u φ' hφ'u).inv.hom.iso.hom.hom.curve.hom, hcc,
            Category.id_comp, hecc, Category.comp_id]
  obtain ⟨ψfwd, hψfwd⟩ := D.hsecExistsHom (Over.mk (u ≫ tautCurveChartG Y n β p q U))
    (D.xOf Y n β p q U b u φ' hφ'u) τ' (ULiftHom.up.mapIso ψiso : (D.xOf Y n β p q U b u φ' hφ'u).fst ≅ τ'.fst).hom hsecEq
  obtain ⟨ψbwd, hψbwd⟩ := D.hsecExistsHom (Over.mk (u ≫ tautCurveChartG Y n β p q U)) τ'
    (D.xOf Y n β p q U b u φ' hφ'u)
    (ULiftHom.up.mapIso (isoM ≪≫ (D.eOfDown Y n β p q U b u φ' hφ'u).symm) : τ'.fst ≅ (D.xOf Y n β p q U b u φ' hφ'u).fst).hom hsecEq2
  have hecc' : (D.eOf Y n β p q U b u φ' hφ'u).hom.down ≫
      (D.eOf Y n β p q U b u φ' hφ'u).inv.down = 𝟙 _ :=
    (D.eOfDown Y n β p q U b u φ' hφ'u).hom_inv_id
  have hecc2' : (D.eOf Y n β p q U b u φ' hφ'u).inv.down ≫
      (D.eOf Y n β p q U b u φ' hφ'u).hom.down = 𝟙 _ :=
    (D.eOfDown Y n β p q U b u φ' hφ'u).inv_hom_id
  let tautIso : (D.xOf Y n β p q U b u φ' hφ'u) ≅ τ' :=
    ⟨ψfwd, ψbwd,
     D.hsecHomEq _ _ _ _ _ (by
       conv_lhs => rw [show (ψfwd ≫ ψbwd).fst = ψfwd.fst ≫ ψbwd.fst from rfl]
       rw [hψfwd, hψbwd]
       simp only [Functor.mapIso_hom, ← Functor.map_comp, ψiso, Iso.trans_hom, Iso.trans_inv,
         Iso.symm_hom, Iso.symm_inv, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc,
         Iso.inv_hom_id_assoc, Category.assoc, Category.comp_id, Category.id_comp, hecc',
         Functor.map_id]
       rfl),
     D.hsecHomEq _ _ _ _ _ (by
       conv_lhs => rw [show (ψbwd ≫ ψfwd).fst = ψbwd.fst ≫ ψfwd.fst from rfl]
       rw [hψfwd, hψbwd]
       simp only [Functor.mapIso_hom, ← Functor.map_comp, ψiso, Iso.trans_hom, Iso.trans_inv,
         Iso.symm_hom, Iso.symm_inv, Category.assoc]
       rw [← Category.assoc (D.eOf Y n β p q U b u φ' hφ'u).inv.down
           (D.eOf Y n β p q U b u φ' hφ'u).hom.down isoM.inv, hecc2', Category.id_comp,
         Iso.hom_inv_id]
       rfl)⟩
  have hψiso : ψiso = (D.eOfDown Y n β p q U b u φ' hφ'u) ≪≫ isoM.symm := rfl
  have htautIso : tautIso.hom = ψfwd := rfl
  let eL : (D.phiObjOf Y n β p q U b u φ' hφ'u).fst ≅ y.fst :=
    ULiftHom.down.mapIso ((D.eAbs.app ⟨op b⟩).toFunctor.mapIso
      ((D.iU.app ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor.mapIso tautIso)) ≪≫
    ULiftHom.down.mapIso (((D.eAbs.app ⟨op b⟩).toFunctor).mapIso (eqToIso hiUτ')) ≪≫
    counitDown
  have hαnat := tautCurveAlphaNat Y n β p q U D b u φ' hφ'u τ' αdown' rfl tautIso.hom ψiso hψfwd
  have hw := tautCurveHw Y n β p q U D b y u hysnd τ' αdown' x'up hiUτ' counitDown
    isoMtarget rfl isoMpre hisoMpre h1 h2 rfl rfl isoM hisoMinv φ' hφ'u ψiso hψiso tautIso.hom hψfwd
    tautIso rfl eL rfl hαnat
  refine ⟨φ', ⟨eqToIso (D.phiObjOf_congr Y n β p q U b φ' rfl hφ'u hφ'u) ≪≫
    CategoricalPullback.mkIso eL (@eqToIso _ ((schemeStack U.base).toSchPseudofunctor.obj ⟨op b⟩).str _ _ hysnd) hw⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- Injectivity of the tautological-curve point family: a map into the chart family
curve is determined by its point of the 2-fibre product over the chart base. -/
theorem tautCurvePhiObjOf_inj (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    [(degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (U : NodalSchemeChart (X := twoFibreProductStack p q)
      (S := (stableMapDMRealization Y n β).X) (TauCeti.Stack.twoFiberProduct.fst p q))
    (D : TautCurveData Y n β p q U) (b : Scheme.{0}) (u : b ⟶ U.base)
    (φ φ' : b ⟶ (tautCurveChartXi Y n β p q U).obj.of.obj.curve.total)
    (hφ : φ ≫ (tautCurveChartXi Y n β p q U).obj.of.obj.curve.toBase = u)
    (hφ' : φ' ≫ (tautCurveChartXi Y n β p q U).obj.of.obj.curve.toBase = u)
    (e : Nonempty (D.phiObjOf Y n β p q U b u φ hφ ≅ D.phiObjOf Y n β p q U b u φ' hφ')) :
    φ = φ' := by
  obtain ⟨e⟩ := e
  haveI : ∀ a, (D.eAbs.app a).toFunctor.IsEquivalence := fun a => D.heAbs a.as.unop
  let E := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence D.eAbs
  let Eapp := (D.eAbs.app ⟨op b⟩).toFunctor.asEquivalence
  have h1 : ((D.iU.app ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor).obj
        (D.xOf Y n β p q U b u φ hφ) =
      (inclFibre (F := (tautologicalCurve Y n β).1) b
        (u ≫ tautCurveChartG Y n β p q U)).obj (D.xOf Y n β p q U b u φ hφ) :=
    D.hiUobj Y n β p q U (Over.mk (u ≫ tautCurveChartG Y n β p q U)) _
  have h2 : ((D.iU.app ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor).obj
        (D.xOf Y n β p q U b u φ' hφ') =
      (inclFibre (F := (tautologicalCurve Y n β).1) b
        (u ≫ tautCurveChartG Y n β p q U)).obj (D.xOf Y n β p q U b u φ' hφ') :=
    D.hiUobj Y n β p q U (Over.mk (u ≫ tautCurveChartG Y n β p q U)) _
  let unitIsoApp : ∀ X : ((HodgeAtoms.Nodes.«def».stack_layer.slice_extension.sliceExtension
        (tautologicalCurve Y n β).1).obj ⟨op b⟩),
      X ≅ ((E.inv.app ⟨op b⟩).toFunctor).obj (((E.hom.app ⟨op b⟩).toFunctor).obj X) :=
    fun X => (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp E.unit ⟨op b⟩)).app X
  let eL : (D.phiObjOf Y n β p q U b u φ hφ).fst ≅ (D.phiObjOf Y n β p q U b u φ' hφ').fst :=
    ⟨e.hom.fst, e.inv.fst, congrArg CategoricalPullback.Hom.fst e.hom_inv_id,
     congrArg CategoricalPullback.Hom.fst e.inv_hom_id⟩
  let upIsoE : ((E.hom.app ⟨op b⟩).toFunctor).obj
        (((D.iU.app ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor).obj
          (D.xOf Y n β p q U b u φ hφ)) ≅
      ((E.hom.app ⟨op b⟩).toFunctor).obj
        (((D.iU.app ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor).obj
          (D.xOf Y n β p q U b u φ' hφ')) :=
    ⟨ULift.up eL.hom, ULift.up eL.inv, congrArg ULift.up eL.hom_inv_id,
     congrArg ULift.up eL.inv_hom_id⟩
  set isoSlice : ((D.iU.app ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor).obj
        (D.xOf Y n β p q U b u φ hφ) ≅
      ((D.iU.app ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor).obj
        (D.xOf Y n β p q U b u φ' hφ') :=
    unitIsoApp _ ≪≫ (E.inv.app ⟨op b⟩).toFunctor.mapIso upIsoE ≪≫ (unitIsoApp _).symm with
    hisoSlice_def
  obtain ⟨θhom, hθhom⟩ :=
    (inclFibre_full (F := (tautologicalCurve Y n β).1) b
      (u ≫ tautCurveChartG Y n β p q U)).map_surjective
      (eqToHom h1.symm ≫ isoSlice.hom ≫ eqToHom h2)
  obtain ⟨θinv, hθinv⟩ :=
    (inclFibre_full (F := (tautologicalCurve Y n β).1) b
      (u ≫ tautCurveChartG Y n β p q U)).map_surjective
      (eqToHom h2.symm ≫ isoSlice.inv ≫ eqToHom h1)
  let counitIsoApp : ∀ Y : ↑(((twoFibreProductStack p q).toSchPseudofunctor.comp
        catULift.{1}).obj ⟨op b⟩),
      ((D.eAbs.app ⟨op b⟩).toFunctor).obj (((E.inv.app ⟨op b⟩).toFunctor).obj Y) ≅ Y :=
    fun Y => (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp E.counit ⟨op b⟩)).app Y
  have htriangle : ∀ X : ((HodgeAtoms.Nodes.«def».stack_layer.slice_extension.sliceExtension
        (tautologicalCurve Y n β).1).obj ⟨op b⟩),
      ((D.eAbs.app ⟨op b⟩).toFunctor).map ((unitIsoApp X).hom) ≫
        (counitIsoApp (((D.eAbs.app ⟨op b⟩).toFunctor).obj X)).hom = 𝟙 _ := by
    intro X
    have hu : (unitIsoApp X).hom =
        ((D.eAbs.app ⟨op b⟩).toFunctor).asEquivalence.unitIso.hom.app X := by
      show ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp E.unit ⟨op b⟩)).hom).app X = _
      rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom,
        Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_unit_hom_as_app,
        Cat.Hom.isoMk_hom]
      rfl
    have huc : (counitIsoApp (((D.eAbs.app ⟨op b⟩).toFunctor).obj X)).hom =
        ((D.eAbs.app ⟨op b⟩).toFunctor).asEquivalence.counitIso.hom.app (((D.eAbs.app ⟨op b⟩).toFunctor).obj X) := by
      show ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp E.counit ⟨op b⟩)).hom).app _ = _
      rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom,
        Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_counit_hom_as_app,
        Cat.Hom.isoMk_hom]
      rfl
    rw [hu, huc]
    exact ((D.eAbs.app ⟨op b⟩).toFunctor).asEquivalence.functor_unit_comp X
  let JfixL := ((D.iU.app ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor).obj
    (D.xOf Y n β p q U b u φ hφ)
  let JfixR := ((D.iU.app ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor).obj
    (D.xOf Y n β p q U b u φ' hφ')
  let HL := ((D.eAbs.app ⟨op b⟩).toFunctor).obj JfixL
  let HR := ((D.eAbs.app ⟨op b⟩).toFunctor).obj JfixR
  have hnat : ((D.eAbs.app ⟨op b⟩).toFunctor).map
        (((E.inv.app ⟨op b⟩).toFunctor).map upIsoE.hom) ≫
      (counitIsoApp HR).hom =
    (counitIsoApp HL).hom ≫ upIsoE.hom := by
    have h0 := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp E.counit ⟨op b⟩)).hom.naturality
      upIsoE.hom
    simp only [Pseudofunctor.StrongTrans.comp_app, Cat.Hom.comp_toFunctor, Functor.comp_map] at h0
    exact h0
  have hcollapse : ((D.eAbs.app ⟨op b⟩).toFunctor).map isoSlice.hom = upIsoE.hom := by
    have hf := htriangle JfixL
    have hf' := htriangle JfixR
    have hisoSlice : isoSlice.hom =
        ((unitIsoApp JfixL).hom ≫
          ((E.inv.app ⟨op b⟩).toFunctor).map upIsoE.hom) ≫
          (unitIsoApp JfixR).inv := by
      rw [hisoSlice_def, Iso.trans_hom, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
        Category.assoc]
    have hfi : ((D.eAbs.app ⟨op b⟩).toFunctor).map
          (unitIsoApp JfixR).inv =
        (counitIsoApp HR).hom := by
      have h3a : ((D.eAbs.app ⟨op b⟩).toFunctor).map
            (unitIsoApp JfixR).hom ≫
          ((D.eAbs.app ⟨op b⟩).toFunctor).map
            (unitIsoApp JfixR).inv = 𝟙 _ := by
        rw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
          CategoryTheory.Functor.map_id]
      exact (cancel_epi (((D.eAbs.app ⟨op b⟩).toFunctor).map
        (unitIsoApp JfixR).hom)).mp (h3a.trans hf'.symm)
    rw [hisoSlice, Functor.map_comp, Functor.map_comp, hfi, Category.assoc, hnat,
      ← Category.assoc, hf, Category.id_comp]
  have hJmap : (D.iU.app ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor
      = inclFibre (F := (tautologicalCurve Y n β).1) b (u ≫ tautCurveChartG Y n β p q U) :=
    D.hiUfun Y n β p q U (Over.mk (u ≫ tautCurveChartG Y n β p q U))
  have hJm : ((D.iU.app ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor).map θhom
      = isoSlice.hom := by
    have hq := functorMapEqToHomConj hJmap θhom
    rw [hq, hθhom]
    simp only [← Category.assoc]
    simp only [eqToHom_trans, trans_self_eq_rfl, eqToHom_refl, Category.id_comp, Category.assoc,
      eqToHom_trans, trans_self_eq_rfl, eqToHom_refl, Category.comp_id]
  have hw' : ULiftHom.down.map (((D.eAbs.app ⟨op b⟩).toFunctor).map
      (((D.iU.app ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor).map θhom))
      = e.hom.fst := by
    rw [hJm, hcollapse]
    rfl
  have hIFaith : ((D.iM.app ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor).Faithful := by
    have hIeq : (D.iM.app ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor
        = inclFibre (F := (degreeStableMapProperty Y n β).fullsubcategory) b
          (u ≫ tautCurveChartG Y n β p q U) := by
      rw [eq_of_heq D.hiMheq]
      exact D.hiMfun Y n β p q U (Over.mk (u ≫ tautCurveChartG Y n β p q U))
    rw [hIeq]
    exact inclFibre_faithful _ _
  have hθcomp : θhom ≫ θinv = 𝟙 _ := by
    refine (inclFibre_faithful (F := (tautologicalCurve Y n β).1) b
      (u ≫ tautCurveChartG Y n β p q U)).map_injective ?_
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id, hθhom, hθinv]
    simp only [Category.assoc]
    conv_lhs => arg 2; arg 2; simp only [← Category.assoc, eqToHom_trans, trans_self_eq_rfl, eqToHom_refl]
    rw [Category.id_comp, ← Category.assoc isoSlice.hom isoSlice.inv (eqToHom h1),
      Iso.hom_inv_id, Category.id_comp]
    simp only [eqToHom_trans, trans_self_eq_rfl, eqToHom_refl]
  have hθcomp' : θinv ≫ θhom = 𝟙 _ := by
    refine (inclFibre_faithful (F := (tautologicalCurve Y n β).1) b
      (u ≫ tautCurveChartG Y n β p q U)).map_injective ?_
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id, hθinv, hθhom]
    simp only [Category.assoc]
    conv_lhs => arg 2; arg 2; simp only [← Category.assoc, eqToHom_trans, trans_self_eq_rfl, eqToHom_refl]
    rw [Category.id_comp, ← Category.assoc isoSlice.inv isoSlice.hom (eqToHom h2),
      Iso.inv_hom_id, Category.id_comp]
    simp only [eqToHom_trans, trans_self_eq_rfl, eqToHom_refl]
  haveI : IsIso θhom := ⟨θinv, hθcomp, hθcomp'⟩
  haveI : IsIso (θhom.fst.down) := by
    refine ⟨θinv.fst.down, ?_, ?_⟩
    · have h : θhom.fst.down ≫ θinv.fst.down = (θhom ≫ θinv).fst.down := rfl
      rw [h, hθcomp]
      rfl
    · have h : θinv.fst.down ≫ θhom.fst.down = (θinv ≫ θhom).fst.down := rfl
      rw [h, hθcomp']
      rfl
  let ψiso : @Iso (↑((degreeStableMapProperty Y n β).fullsubcategory.obj
      ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩)) _
      (D.xOf Y n β p q U b u φ hφ).fst (D.xOf Y n β p q U b u φ' hφ').fst :=
    asIso (θhom.fst.down)
  have hαnat := tautCurveAlphaNat Y n β p q U D b u φ hφ (D.xOf Y n β p q U b u φ' hφ')
    (D.alphaDownOf Y n β p q U b u φ' hφ') rfl θhom ψiso rfl
  rw [hw', show (asIso (θhom.fst.down)).hom = θhom.fst.down from rfl] at hαnat
  have hLw : ((U.toBase.app ⟨op b⟩).toFunctor).map e.hom.snd = 𝟙 _ := by
    haveI : IsDiscrete ((schemeStack U.base).toSchPseudofunctor.obj ⟨op b⟩) :=
      TauCeti.AlgebraicGeometry.StackInGroupoids.isDiscrete_ofSheaf_obj _ _
    rw [Subsingleton.elim e.hom.snd (𝟙 _), CategoryTheory.Functor.map_id]
  have hw := e.hom.w
  rw [hLw, Category.comp_id] at hw
  have hφ'iso : (D.phiObjOf Y n β p q U b u φ' hφ').iso.hom =
      (D.alphaDownOf Y n β p q U b u φ' hφ').hom ≫
        ((D.iM.app ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor).map
          (D.eOfDown Y n β p q U b u φ' hφ').hom ≫
        (D.iMIso Y n β p q U b u).hom := rfl
  have hφiso : (D.phiObjOf Y n β p q U b u φ hφ).iso.hom =
      (D.alphaDownOf Y n β p q U b u φ hφ).hom ≫
        ((D.iM.app ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor).map
          (D.eOfDown Y n β p q U b u φ hφ).hom ≫
        (D.iMIso Y n β p q U b u).hom := rfl
  rw [hφ'iso, hφiso] at hw
  simp only [← Category.assoc] at hw
  rw [cancel_mono (D.iMIso Y n β p q U b u).hom] at hw
  rw [hαnat] at hw
  rw [Category.assoc, ← Functor.map_comp,
    cancel_epi (D.alphaDownOf Y n β p q U b u φ hφ).hom] at hw
  have h4 : θhom.fst.down ≫ (D.eOfDown Y n β p q U b u φ' hφ').hom =
      (D.eOfDown Y n β p q U b u φ hφ).hom := hIFaith.map_injective hw
  have hθhom_fst : θhom.fst.down = (D.eOfDown Y n β p q U b u φ hφ).hom ≫
      (D.eOfDown Y n β p q U b u φ' hφ').inv :=
    (Iso.eq_comp_inv (D.eOfDown Y n β p q U b u φ' hφ')).mpr h4
  have hz : D.zOf Y n β p q U b u φ hφ = D.zOf Y n β p q U b u φ' hφ' := by
    calc D.zOf Y n β p q U b u φ hφ
        = D.sec (Over.mk (u ≫ tautCurveChartG Y n β p q U)) (D.xOf Y n β p q U b u φ hφ) ≫
          (D.eOfDown Y n β p q U b u φ hφ).hom.hom.iso.hom.hom.curve.hom :=
          (D.hxOf Y n β p q U b u φ hφ).symm
      _ = D.sec (Over.mk (u ≫ tautCurveChartG Y n β p q U)) (D.xOf Y n β p q U b u φ' hφ') ≫
          (D.eOfDown Y n β p q U b u φ' hφ').hom.hom.iso.hom.hom.curve.hom := by
          rw [← D.hsecHom (Over.mk (u ≫ tautCurveChartG Y n β p q U)) _ _ θhom, hθhom_fst]
          simp only [MarkedMapPrestack.crv_comp, ObjectProperty.FullSubcategory.comp_hom, PointedPrestableFamily.comp_hom,
            PrestableMap.comp_curve, Category.assoc]
          rw [show ((D.eOf Y n β p q U b u φ hφ).hom.down ≫
                (D.eOf Y n β p q U b u φ' hφ').inv.down).hom.iso.hom.hom.curve.hom ≫
                (D.eOf Y n β p q U b u φ' hφ').hom.down.hom.iso.hom.hom.curve.hom =
              (D.eOf Y n β p q U b u φ hφ).hom.down.hom.iso.hom.hom.curve.hom from by
            rw [ObjectProperty.FullSubcategory.comp_hom, MarkedMapPrestack.crv_comp, Category.assoc]
            rw [show (D.eOf Y n β p q U b u φ' hφ').inv.down.hom.iso.hom.hom.curve.hom ≫
                (D.eOf Y n β p q U b u φ' hφ').hom.down.hom.iso.hom.hom.curve.hom = 𝟙 _ from by
              have h := congrArg (fun m => m.hom.iso.hom.hom.curve.hom)
                (D.eOfDown Y n β p q U b u φ' hφ').inv_hom_id
              rw [ObjectProperty.FullSubcategory.comp_hom, MarkedMapPrestack.crv_comp] at h
              exact h]
            rw [Category.comp_id]]
      _ = D.zOf Y n β p q U b u φ' hφ' := D.hxOf Y n β p q U b u φ' hφ'
  calc φ = D.zOf Y n β p q U b u φ hφ ≫ tautCurveR Y n β p q U b u :=
        (D.hzOf_fst Y n β p q U b u φ hφ).symm
    _ = D.zOf Y n β p q U b u φ' hφ' ≫ tautCurveR Y n β p q U b u := by rw [hz]
    _ = φ' := D.hzOf_fst Y n β p q U b u φ' hφ'

end HodgeAtoms.Stack
