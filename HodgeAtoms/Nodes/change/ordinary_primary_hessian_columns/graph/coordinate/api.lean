module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.marked_map_reindex_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api.reindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_sections_public.universalSections
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.marked_map_reindex_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1a_reindex
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1a_reindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_reindex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.curve_reindex
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.curve_reindex
import HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns.graph.marking.api
import HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns.graph.permutation.api

public noncomputable section

open CategoryTheory Opposite Bicategory Limits
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option cleanup.letToHave false

theorem universalSections_snd_reindex
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (σ : Equiv.Perm (Fin n)) :
    letI := degreeStableMapProperty_isClosed Y n β
    let S : Scheme.{0} := Spec (.of ℂ)
    let abs : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ LocallyDiscrete Scheme.{0}ᵒᵖ :=
      (Over.forget S).op.toPseudofunctor
    let _q := degreeForgetfulMorphism Y n β
    let _piUniv :=
      Pseudofunctor.StrongTrans.vcomp
        (liftStrongTrans.{1} ((universalPrestableCurve.{0} n).projectionOver S))
        (markedCurveStackLiftToFamilies n S)
    let rSliceOf (τ : Equiv.Perm (Fin n)) :=
      markedMapReindexSlice Y.structureMap n (degreeStableMapProperty Y n β) τ
        (fun T η hη => degreeStableMapProperty_reindex Y n β (T := T) η τ hη)
    let _RfamOf (τ : Equiv.Perm (Fin n)) :=
      abs.whiskerLeft (markedCurveFamiliesReindex.{0} n τ)
    let RcurOf (τ : Equiv.Perm (Fin n)) :=
      liftStrongTrans.{1} (abs.whiskerLeft (curvePseudofunctorReindex.{0} n τ))
    ∀ j T (ξ : ((degreeStableMapProperty Y n β).fullsubcategory.comp catULift.{1}).obj T),
    let x := ((universalSections Y n β (σ j)).app T).toFunctor.obj ξ
    let y := ((universalSections Y n β j).app T).toFunctor.obj
      (((liftStrongTrans.{1} (rSliceOf σ)).app T).toFunctor.obj ξ)
    ((RcurOf σ).app T).toFunctor.obj x.snd = y.snd := by
  let := degreeStableMapProperty_isClosed Y n β
  intro S abs q piUniv rSliceOf RfamOf RcurOf j T ξ x y
  let r := ((liftStrongTrans.{1} (rSliceOf σ)).app T).toFunctor
  let L := (ULiftHom.up : _ ⥤ ULiftHom.{1} (MarkedCurveSections.Curve n T.as.unop.left))
  let shr := ShrinkHoms.functor.{0} ((markedCurveFamilies.{0} n).obj ⟨op T.as.unop.left⟩)
  let mark := MarkedCurveSections.markingFunctor n j T.as.unop.left
  let Z := (q.app T).toFunctor.obj ξ
  have hZ : ((RfamOf σ).app T).toFunctor.obj Z = (q.app T).toFunctor.obj (r.obj ξ) := rfl
  exact (congrArg ((RcurOf σ).app T).toFunctor.obj
    (universalSections_snd_marking Y n β (σ j) T ξ)).trans
    ((congrArg L.obj (markingFunctor_reindex n σ j T.as.unop.left Z)).trans
      ((congrArg (fun z => L.obj (mark.obj (shr.obj z))) hZ).trans
        (universalSections_snd_marking Y n β j T (r.obj ξ)).symm))

end HodgeAtoms.Stack
