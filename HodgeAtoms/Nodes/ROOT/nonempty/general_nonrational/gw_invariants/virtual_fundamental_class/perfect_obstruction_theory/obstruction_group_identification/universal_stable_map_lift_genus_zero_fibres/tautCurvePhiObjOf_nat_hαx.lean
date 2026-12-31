module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.hasAffineNodalSchemeCharts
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
/-- Naturality of `α` at the base change of a point of the tautological curve. -/
theorem tautCurvePhiObjOf_nat_hαx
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
    (alphaDownComp
        (F := ((D.iU ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft
          (D.eAbs ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst p q))).app
            ⟨op (Over.mk ((s ≫ u) ≫ tautCurveChartG Y n β p q U))⟩).toFunctor)
        (G := (((tautologicalCurve Y n β).2 ≫ liftStrongTrans.{1} D.iM).app
            ⟨op (Over.mk ((s ≫ u) ≫ tautCurveChartG Y n β p q U))⟩).toFunctor)
        (B := ↑((stableMapDMRealization Y n β).X.toSchPseudofunctor.obj ⟨op b'⟩))
        (Cat.Hom.toNatIso (D.α ⟨op (Over.mk ((s ≫ u) ≫ tautCurveChartG Y n β p q U))⟩))
        ((((tautologicalCurve Y n β).1.map
          (Over.homMk s (Category.assoc s u (tautCurveChartG Y n β p q U)).symm :
            Over.mk ((s ≫ u) ≫ tautCurveChartG Y n β p q U) ⟶
              Over.mk (u ≫ tautCurveChartG Y n β p q U)).op.toLoc).toFunctor).obj
          (D.xOf Y n β p q U b u φ hφ))).hom ≫
      ((Cat.Hom.toNatIso (D.iM.naturality
        (Over.homMk s (Category.assoc s u (tautCurveChartG Y n β p q U)).symm :
          Over.mk ((s ≫ u) ≫ tautCurveChartG Y n β p q U) ⟶
            Over.mk (u ≫ tautCurveChartG Y n β p q U)).op.toLoc)).app
        (D.xOf Y n β p q U b u φ hφ).fst).hom
    = (((TauCeti.Stack.twoFiberProduct.fst p q).app ⟨op b'⟩).toFunctor).map
        (((Cat.Hom.toNatIso
          ((D.iU ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft D.eAbs).naturality
            (Over.homMk s (Category.assoc s u (tautCurveChartG Y n β p q U)).symm :
              Over.mk ((s ≫ u) ≫ tautCurveChartG Y n β p q U) ⟶
                Over.mk (u ≫ tautCurveChartG Y n β p q U)).op.toLoc)).app
          (D.xOf Y n β p q U b u φ hφ)).hom.down) ≫
      ((((stableMapDMRealization Y n β).X.toSchPseudofunctor.map s.op.toLoc).toFunctor).map
        (D.alphaDownOf Y n β p q U b u φ hφ).hom) := by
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
  let W := D.iU ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft D.eAbs
  let P' := ((TauCeti.Stack.twoFiberProduct.fst p q).app ⟨op b'⟩).toFunctor
  let A := D.alphaDownOf Y n β p q U b u φ hφ
  have h := congrArg (fun τ => τ.toNatTrans.app x) (D.hα (t.op.toLoc))
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app] at h
  have h' := congrArg (fun m => ULiftHom.down.map m) h
  simp only [CategoryTheory.Functor.map_comp] at h'
  have hL1 :
      ULiftHom.down.map ((D.α ⟨op T'⟩).hom.toNatTrans.app y) =
        (ULiftHom.down.mapIso ((Cat.Hom.toNatIso (D.α ⟨op T'⟩)).app y)).hom := by
    rfl
  have hL2 :
      ULiftHom.down.map
        ((((tautologicalCurve Y n β).2 ≫ liftStrongTrans.{1} D.iM).naturality
          t.op.toLoc).hom.toNatTrans.app x) =
        ((Cat.Hom.toNatIso (D.iM.naturality t.op.toLoc)).app x.fst).hom := by
    have hstep :
        ULiftHom.down.map
          ((((tautologicalCurve Y n β).2 ≫ liftStrongTrans.{1} D.iM).naturality
            t.op.toLoc).hom.toNatTrans.app x) =
          (D.iM.naturality t.op.toLoc).hom.toNatTrans.app
            (((tautologicalCurve Y n β).2.app ⟨op T⟩).toFunctor.obj x) := by
      rw [CategoryTheory.Pseudofunctor.StrongTrans.comp_naturality_hom_app]
      have hη : ((tautologicalCurve Y n β).2.naturality t.op.toLoc).hom.toNatTrans.app x = 𝟙 _ :=
        rfl
      rw [hη]
      simp only [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id,
        Category.id_comp]
      rw [ULiftHom.down_map, HodgeAtoms.Stack.liftStrongTrans_naturality_hom_down]
    refine hstep.trans ?_
    simp only [Cat.Hom.toNatIso_hom, Iso.app_hom, Cat.Hom.toNatIso]
    rfl
  have hR1 :
      ULiftHom.down.map
        ((((D.iU ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft
            (D.eAbs ≫ liftStrongTrans.{1}
              (TauCeti.Stack.twoFiberProduct.fst p q))).naturality
                t.op.toLoc).hom.toNatTrans.app x)) =
        P'.map (((Cat.Hom.toNatIso (W.naturality t.op.toLoc)).app x).hom.down) := by
    have hWnat :
        ((Cat.Hom.toNatIso (W.naturality t.op.toLoc)).app x).hom.down =
          ((W.naturality t.op.toLoc).hom.toNatTrans.app x).down := by
      rfl
    rw [hWnat, ULiftHom.down_map]
    simp only [W, P',
      CategoryTheory.Pseudofunctor.StrongTrans.comp_naturality_hom_app,
      CategoryTheory.Pseudofunctor.StrongTrans.comp_app,
      CategoryTheory.Pseudofunctor.whiskerLeft_app,
      CategoryTheory.Pseudofunctor.whiskerLeft_naturality,
      HodgeAtoms.Stack.liftStrongTrans_app,
      HodgeAtoms.Stack.catULift_map_map,
      HodgeAtoms.Stack.catULift_comp_down,
      HodgeAtoms.Stack.liftStrongTrans_naturality_hom_down,
      CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
    rw [HodgeAtoms.Stack.catULift_comp_down
        (F := (stableMapDMRealization Y n β).X.toSchPseudofunctor)]
    rw [HodgeAtoms.Stack.catULift_comp_down
        (F := (stableMapDMRealization Y n β).X.toSchPseudofunctor)]
    rw [HodgeAtoms.Stack.catULift_comp_down
        (F := (twoFibreProductStack p q).toSchPseudofunctor)]
    rw [CategoryTheory.Functor.map_comp]
    have hFirst :
        (((((Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft
            (D.eAbs ≫ liftStrongTrans.{1}
              (TauCeti.Stack.twoFiberProduct.fst p q))).app ⟨op T'⟩).toFunctor.map
            ((D.iU.naturality t.op.toLoc).hom.toNatTrans.app x))).down =
          P'.map (((((Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft
            D.eAbs).app ⟨op T'⟩).toFunctor.map
            ((D.iU.naturality t.op.toLoc).hom.toNatTrans.app x))).down := by
      simp only [P', Pseudofunctor.whiskerLeft_app, Pseudofunctor.whiskerLeft_app,
        Pseudofunctor.StrongTrans.comp_app, HodgeAtoms.Stack.liftStrongTrans_app,
        HodgeAtoms.Stack.catULift_map_map]
      rfl
    have hThird :
        ((TauCeti.Stack.twoFiberProduct.fst p q).naturality
          ((Over.forget (Spec (.of ℂ))).op.toPseudofunctor.map t.op.toLoc)).hom.toNatTrans.app
            ((D.eAbs.app ((Over.forget (Spec (.of ℂ))).op.toPseudofunctor.obj ⟨op T⟩)).toFunctor.obj
              ((D.iU.app ⟨op T⟩).toFunctor.obj x)) = 𝟙 _ := by
      rfl
    rw [hFirst]
    rw [HodgeAtoms.Stack.liftStrongTrans_naturality_hom_down]
    rw [hThird]
    have hMid :
        (((TauCeti.Stack.twoFiberProduct.fst p q).app
            ((Over.forget (Spec (.of ℂ))).op.toPseudofunctor.obj ⟨op T'⟩)).toFunctor.map
          ((D.eAbs.naturality
            ((Over.forget (Spec (.of ℂ))).op.toPseudofunctor.map t.op.toLoc)).hom.toNatTrans.app
              ((D.iU.app ⟨op T⟩).toFunctor.obj x)).down) =
        P'.map
          ((D.eAbs.naturality
            ((Over.forget (Spec (.of ℂ))).op.toPseudofunctor.map t.op.toLoc)).hom.toNatTrans.app
              ((D.iU.app ⟨op T⟩).toFunctor.obj x)).down := by
      rfl
    rw [hMid]
    simp only [ULift.down_up]
    refine congrArg (fun z =>
      P'.map ((((Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft D.eAbs).app
        ⟨op T'⟩).toFunctor.map
          ((D.iU.naturality t.op.toLoc).hom.toNatTrans.app x)).down ≫ z) ?_
    exact Category.comp_id _
  have hR2 :
      ULiftHom.down.map
        (((((Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
            ((stableMapDMRealization Y n β).X.toSchPseudofunctor.comp
              catULift.{1})).map t.op.toLoc).toFunctor).map
          ((D.α ⟨op T⟩).hom.toNatTrans.app x)) =
        (((stableMapDMRealization Y n β).X.toSchPseudofunctor.map s.op.toLoc).toFunctor.map A.hom) := by
    set f := (D.α ⟨op T⟩).hom.toNatTrans.app x with hf
    have h := down_map_comp_map_heq (Spec (.of ℂ))
      (stableMapDMRealization Y n β).X.toSchPseudofunctor t.op.toLoc
      A.hom f (by rfl) s.op.toLoc (by rfl)
    with_reducible exact eq_of_heq h
  rw [hL1, hL2, hR1, hR2] at h'
  with_reducible exact h'

end HodgeAtoms.Stack
