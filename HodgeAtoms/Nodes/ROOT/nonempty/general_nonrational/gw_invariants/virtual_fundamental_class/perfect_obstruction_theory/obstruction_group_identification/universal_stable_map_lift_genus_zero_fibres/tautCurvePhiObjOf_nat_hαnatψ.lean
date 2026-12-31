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
/-- Naturality of the lowered projection comparison `D.α` at a lifted morphism `ψ` of the
tautological curve. -/
theorem tautCurvePhiObjOf_nat_hαnatψ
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
    (hφ : φ ≫ (tautCurveChartXi Y n β p q U).obj.of.obj.curve.toBase = u)
    (ψ : D.xOf Y n β p q U b' (s ≫ u) (s ≫ φ) (by rw [Category.assoc, hφ]) ≅
      (((tautologicalCurve Y n β).1.map
        (Over.homMk s (Category.assoc s u (tautCurveChartG Y n β p q U)).symm :
          Over.mk ((s ≫ u) ≫ tautCurveChartG Y n β p q U) ⟶
            Over.mk (u ≫ tautCurveChartG Y n β p q U)).op.toLoc).toFunctor).obj
        (D.xOf Y n β p q U b u φ hφ)) :
    (((TauCeti.Stack.twoFiberProduct.fst p q).app ⟨op b'⟩).toFunctor).map
        (((D.iU ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft D.eAbs).app
          ⟨op (Over.mk ((s ≫ u) ≫ tautCurveChartG Y n β p q U))⟩).toFunctor.map ψ.hom).down ≫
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
          (D.xOf Y n β p q U b u φ hφ))).hom
    = (D.alphaDownOf Y n β p q U b' (s ≫ u) (s ≫ φ)
        (by rw [Category.assoc, hφ])).hom ≫
      ((D.iM.app ⟨op (Over.mk ((s ≫ u) ≫ tautCurveChartG Y n β p q U))⟩).toFunctor).map
        ψ.hom.fst.down := by
  let c := (tautCurveChartXi Y n β p q U).obj.of.obj.curve.toBase
  let T : Over (Spec (.of ℂ)) := Over.mk (u ≫ tautCurveChartG Y n β p q U)
  let T' : Over (Spec (.of ℂ)) := Over.mk ((s ≫ u) ≫ tautCurveChartG Y n β p q U)
  let a : T ⟶ Over.mk (tautCurveChartG Y n β p q U) := Over.homMk u rfl
  let t : T' ⟶ T :=
    Over.homMk s (Category.assoc s u (tautCurveChartG Y n β p q U)).symm
  have hφ' : (s ≫ φ) ≫ c = s ≫ u := by rw [Category.assoc, hφ]
  let x := D.xOf Y n β p q U b u φ hφ
  let y := (((tautologicalCurve Y n β).1.map t.op.toLoc).toFunctor).obj x
  let W := D.iU ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft D.eAbs
  let P' := ((TauCeti.Stack.twoFiberProduct.fst p q).app ⟨op b'⟩).toFunctor
  let A' := D.alphaDownOf Y n β p q U b' (s ≫ u) (s ≫ φ) hφ'
  dsimp only at ψ ⊢
  have h := ((Cat.Hom.toNatIso (D.α ⟨op T'⟩)).hom.naturality ψ.hom)
  have hdown := congrArg (fun m => ULiftHom.down.map m) h
  simp only [CategoryTheory.Functor.map_comp] at hdown
  have hFL :
      ULiftHom.down.map
        (((D.iU ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft
            (D.eAbs ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst p q))).app
              ⟨op T'⟩).toFunctor.map ψ.hom) =
        P'.map ((W.app ⟨op T'⟩).toFunctor.map ψ.hom).down := by
    rfl
  have hFR :
      ULiftHom.down.map
        ((((tautologicalCurve Y n β).2 ≫ liftStrongTrans.{1} D.iM).app
            ⟨op T'⟩).toFunctor.map ψ.hom) =
        ((D.iM.app ⟨op T'⟩).toFunctor).map ψ.hom.fst.down := by
    rfl
  simpa only [hFL, hFR, P', A', alphaDownComp, Cat.Hom.toNatIso_hom, Iso.app_hom,
    Functor.mapIso_hom, Cat.Hom.toNatIso] using hdown

end HodgeAtoms.Stack
