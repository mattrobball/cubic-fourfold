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
/-- Naturality of the comparison isomorphism `iMIso` of the tautological-curve chart
point under restriction along a morphism `s` of test schemes. -/
theorem tautCurveIMIso_nat
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    [(degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (U : NodalSchemeChart (X := twoFibreProductStack p q)
      (S := (stableMapDMRealization Y n β).X) (TauCeti.Stack.twoFiberProduct.fst p q))
    (D : TautCurveData Y n β p q U)
    (b b' : Scheme.{0}) (s : b' ⟶ b) (u : b ⟶ U.base) :
    let g := tautCurveChartG Y n β p q U
    let ξ := tautCurveChartXi Y n β p q U
    let T : Over (Spec (.of ℂ)) := Over.mk (u ≫ g)
    let T' : Over (Spec (.of ℂ)) := Over.mk ((s ≫ u) ≫ g)
    let a : T ⟶ Over.mk g := Over.homMk u rfl
    let t : T' ⟶ T := Over.homMk s (Category.assoc s u g).symm
    let C := (Cat.Hom.toNatIso (((degreeStableMapProperty Y n β).fullsubcategory).mapComp
      a.op.toLoc t.op.toLoc)).app ξ
    (((D.iM.app ⟨op T'⟩).toFunctor).map C.hom) ≫
      ((Cat.Hom.toNatIso (D.iM.naturality t.op.toLoc)).app
        (tautCurveΞ Y n β p q U b u)).hom ≫
      ((((stableMapDMRealization Y n β).X.toSchPseudofunctor.map s.op.toLoc).toFunctor).map
        ((D.iMIso Y n β p q U b u).hom)) ≫
      ((Cat.Hom.toNatIso (U.toBase.naturality s.op.toLoc)).app
        (ULift.up (Discrete.mk u))).inv
    = (D.iMIso Y n β p q U b' (s ≫ u)).hom := by
  dsimp only
  have hiMIso : ∀ (b : Scheme.{0}) (u : b ⟶ U.base),
      (D.iMIso Y n β p q U b u).hom =
        (compIso (Spec (.of ℂ))
          (degreeStableMapProperty Y n β).fullsubcategory
          (stableMapDMRealization Y n β).X.toSchPseudofunctor
          D.iM U.base U.toBase
          (tautCurveChartG Y n β p q U) (tautCurveChartXi Y n β p q U)
          (eqToIso (D.iM_chartXi Y n β p q U)) b u).hom := by
    intro b u
    rw [TautCurveData.iMIso_hom, compIso_hom]
    simp only [schemeStackPoint, eqToIso.hom]
  rw [hiMIso b u, hiMIso b' (s ≫ u)]
  with_reducible exact (compIso_nat (Spec (.of ℂ))
    (degreeStableMapProperty Y n β).fullsubcategory
    (stableMapDMRealization Y n β).X.toSchPseudofunctor
    D.iM U.base U.toBase
    (tautCurveChartG Y n β p q U) (tautCurveChartXi Y n β p q U)
    (eqToIso (D.iM_chartXi Y n β p q U)) b b' s u)

end HodgeAtoms.Stack
