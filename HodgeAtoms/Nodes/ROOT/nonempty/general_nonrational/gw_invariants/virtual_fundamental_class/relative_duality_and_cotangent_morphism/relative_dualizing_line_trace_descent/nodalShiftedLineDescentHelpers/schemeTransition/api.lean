module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.schemeTransition
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.schemeTransition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.commonCurve
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.commonCurve
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.baseCell
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.baseCell

import HodgeAtoms.Nodes.def.chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order_comodule_action_2cells
public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u v u₁ v₁
local notation "Oet[" X "]" => structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "P(" m ")" => Sheaf.modulePullback _ _ m
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g


variable {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false
local notation "pt[" k "]" => ULift.up (Discrete.mk k)

theorem nodalChartTransitionOnScheme_def (U V : NodalSchemeChart f)
    (T : Scheme.{u}) (k_U : T ⟶ U.curve) (k_V : T ⟶ V.curve)
    (e : Cell(schemeStack T, X; (schemeStackMap k_U).vcomp U.toCurve,
      (schemeStackMap k_V).vcomp V.toCurve)) :
    nodalChartTransitionOnScheme U V T k_U k_V e =
      transitionOfCommonPullback (nodalCommonPullbackOfCell U V T k_U k_V e).val := by rfl

variable (U V : NodalSchemeChart f) {T : Scheme.{u}} {b : T ⟶ U.base} {c : T ⟶ V.base}
  (α : Cell(schemeStack T, S; (schemeStackMap b).vcomp U.toBase,
      (schemeStackMap c).vcomp V.toBase))

theorem nodalChartRelated_iff {R : Scheme.{u}} (q : R ⟶ T) (x : R ⟶ U.curve) (y : R ⟶ V.curve) :
    nodalChartRelated U V α q x y ↔
  ∃ (hx : x ≫ U.family = q ≫ b) (hy : y ≫ V.family = q ≫ c)
    (i : (U.toCurve.app ⟨op R⟩).toFunctor.obj pt[x] ≅ (V.toCurve.app ⟨op R⟩).toFunctor.obj pt[y]),
    (f.app ⟨op R⟩).toFunctor.map i.hom ≫ ((V.cartesian.comm.hom.as.app ⟨op R⟩).toNatTrans.app pt[y]) ≫
        (V.toBase.app ⟨op R⟩).toFunctor.map (eqToHom (congrArg (fun z : R ⟶ V.base => pt[z]) hy)) =
      ((U.cartesian.comm.hom.as.app ⟨op R⟩).toNatTrans.app pt[x]) ≫
        (U.toBase.app ⟨op R⟩).toFunctor.map (eqToHom (congrArg (fun z : R ⟶ U.base => pt[z]) hx)) ≫
        ((α.hom.as.app ⟨op R⟩).toNatTrans.app pt[q]) := by rfl


/-- Compatible point comparisons compose over the composite base cell. -/
theorem nodalChartRelated_trans (W : NodalSchemeChart f) {d : T ⟶ W.base}
    (β : Cell(schemeStack T, S; (schemeStackMap c).vcomp V.toBase,
      (schemeStackMap d).vcomp W.toBase))
    {R : Scheme.{u}} {q : R ⟶ T} {x : R ⟶ U.curve} {y : R ⟶ V.curve} {z : R ⟶ W.curve}
    (h : nodalChartRelated U V α q x y) (h' : nodalChartRelated V W β q y z) :
    nodalChartRelated U W (α ≪≫ β) q x z := by
  obtain ⟨hx, hy, i, hi⟩ := h
  obtain ⟨_, hz, j, hj⟩ := h'
  refine ⟨hx, hz, i ≪≫ j, ?_⟩
  simp only [Iso.trans_hom, Functor.map_comp, Category.assoc, hj]
  have ht := congrArg (· ≫ (β.hom.as.app ⟨op R⟩).toNatTrans.app pt[q]) hi
  simp only [Category.assoc] at ht
  exact ht

/-- The two intervening chart legs cancel under composition of base cells. -/
theorem baseCellOfCurveCell_trans (W : NodalSchemeChart f)
    (k : T ⟶ U.curve) (l : T ⟶ V.curve) (m : T ⟶ W.curve)
    (e : Cell(schemeStack T, X; (schemeStackMap k).vcomp U.toCurve,
      (schemeStackMap l).vcomp V.toCurve))
    (g : Cell(schemeStack T, X; (schemeStackMap l).vcomp V.toCurve,
      (schemeStackMap m).vcomp W.toCurve)) :
    baseCellOfCurveCell U W k m (e ≪≫ g) =
      baseCellOfCurveCell U V k l e ≪≫ baseCellOfCurveCell V W l m g := by
  apply Iso.ext
  simp only [baseCellOfCurveCell, whiskerRightIso_trans, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Iso.hom_inv_id_assoc]

end HodgeAtoms
