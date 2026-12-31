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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.universal_stable_map_lift_genus_zero_fibres.hnat_iM_d_general

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Limits Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the slice-inclusion comparison along the base change of the chart point. -/
theorem tautCurvePhiObjOf_nat_hnat_iM_d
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
    ((Cat.Hom.toNatIso (D.iM.naturality
      (Over.homMk s (Category.assoc s u (tautCurveChartG Y n β p q U)).symm :
        Over.mk ((s ≫ u) ≫ tautCurveChartG Y n β p q U) ⟶
          Over.mk (u ≫ tautCurveChartG Y n β p q U)).op.toLoc)).app
      (D.xOf Y n β p q U b u φ hφ).fst).hom ≫
      ((((stableMapDMRealization Y n β).X.toSchPseudofunctor.map s.op.toLoc).toFunctor).map
        ((D.iM.app ⟨op (Over.mk (u ≫ tautCurveChartG Y n β p q U))⟩).toFunctor.map
          (D.eOfDown Y n β p q U b u φ hφ).hom))
    = ((D.iM.app ⟨op (Over.mk ((s ≫ u) ≫ tautCurveChartG Y n β p q U))⟩).toFunctor).map
        ((((degreeStableMapProperty Y n β).fullsubcategory.map
          (Over.homMk s (Category.assoc s u (tautCurveChartG Y n β p q U)).symm :
            Over.mk ((s ≫ u) ≫ tautCurveChartG Y n β p q U) ⟶
              Over.mk (u ≫ tautCurveChartG Y n β p q U)).op.toLoc).toFunctor).map
          (D.eOfDown Y n β p q U b u φ hφ).hom) ≫
      ((Cat.Hom.toNatIso (D.iM.naturality
        (Over.homMk s (Category.assoc s u (tautCurveChartG Y n β p q U)).symm :
          Over.mk ((s ≫ u) ≫ tautCurveChartG Y n β p q U) ⟶
            Over.mk (u ≫ tautCurveChartG Y n β p q U)).op.toLoc)).app
        (tautCurveΞ Y n β p q U b u)).hom := by
  exact hnat_iM_d_general (Spec (.of ℂ))
    ((degreeStableMapProperty Y n β).fullsubcategory)
    ((stableMapDMRealization Y n β).X.toSchPseudofunctor)
    D.iM
    (Over.homMk s (Category.assoc s u (tautCurveChartG Y n β p q U)).symm :
      Over.mk ((s ≫ u) ≫ tautCurveChartG Y n β p q U) ⟶
        Over.mk (u ≫ tautCurveChartG Y n β p q U))
    (T := Over.mk (u ≫ tautCurveChartG Y n β p q U))
    (T' := Over.mk ((s ≫ u) ≫ tautCurveChartG Y n β p q U))
    (x := (D.xOf Y n β p q U b u φ hφ).fst)
    (Ξ := tautCurveΞ Y n β p q U b u)
    (dhom := (D.eOfDown Y n β p q U b u φ hφ).hom)

end HodgeAtoms.Stack
