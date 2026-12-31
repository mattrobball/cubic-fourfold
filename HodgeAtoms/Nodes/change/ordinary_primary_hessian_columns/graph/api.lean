module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.marked_map_reindex_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api.reindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_sections_public.universalSections
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_sections_public.universalSections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.curve_reindex
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.marked_map_reindex_slice
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.curve_reindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1a_reindex
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1a_reindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_reindex
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_reindex
public import HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns.curve_comparison.api
import HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns.graph.pullback_graph
import HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns.graph.identity.api
import HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns.graph.coordinate.api

public noncomputable section

open CategoryTheory Opposite Bicategory Limits
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option cleanup.letToHave false

/-- The graph of a relabelled marking agrees pointwise over the base
with the induced image of the original graph. -/
theorem reindex_section_point
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (σ : Equiv.Perm (Fin n)) :
    letI := degreeStableMapProperty_isClosed Y n β
    let S : Scheme.{0} := Spec (.of ℂ)
    let abs : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ LocallyDiscrete Scheme.{0}ᵒᵖ :=
      (Over.forget S).op.toPseudofunctor
    let q := degreeForgetfulMorphism Y n β
    let piUniv :=
      Pseudofunctor.StrongTrans.vcomp
        (liftStrongTrans.{1} ((universalPrestableCurve.{0} n).projectionOver S))
        (markedCurveStackLiftToFamilies n S)
    let rSliceOf (τ : Equiv.Perm (Fin n)) :=
      markedMapReindexSlice Y.structureMap n (degreeStableMapProperty Y n β) τ
        (fun T η hη => degreeStableMapProperty_reindex Y n β (T := T) η τ hη)
    let RfamOf (τ : Equiv.Perm (Fin n)) :=
      abs.whiskerLeft (markedCurveFamiliesReindex.{0} n τ)
    let RcurOf (τ : Equiv.Perm (Fin n)) :=
      liftStrongTrans.{1} (abs.whiskerLeft (curvePseudofunctorReindex.{0} n τ))
    let mkEq (τ : Equiv.Perm (Fin n)) := (reindex_forgetful_cell Y.structureMap n (degreeStableMapProperty Y n β) τ (fun T η hη => degreeStableMapProperty_reindex Y n β (T := T) η τ hη)).choose
    let mkEpi (τ : Equiv.Perm (Fin n)) := (reindex_projection_cell n τ).choose
    let fst := TauCeti.Stack.twoFiberProduct.fst.{0, 1, 0, 1} q piUniv
    let snd := TauCeti.Stack.twoFiberProduct.snd.{0, 1, 0, 1} q piUniv
    let buildE (τ : Equiv.Perm (Fin n)) :
        (fst ≫ liftStrongTrans.{1} (rSliceOf τ)) ≫ q ≅ (snd ≫ RcurOf τ) ≫ piUniv :=
      (α_ fst (liftStrongTrans.{1} (rSliceOf τ)) q) ≪≫
      Bicategory.whiskerLeftIso fst (mkEq τ) ≪≫
      (α_ fst q (RfamOf τ)).symm ≪≫
      Bicategory.whiskerRightIso (TauCeti.Stack.twoFiberProduct.iso q piUniv) (RfamOf τ) ≪≫
      (α_ snd piUniv (RfamOf τ)) ≪≫
      Bicategory.whiskerLeftIso snd (mkEpi τ).symm ≪≫
      (α_ snd (RcurOf τ) piUniv).symm
    let rhoOf (τ : Equiv.Perm (Fin n)) :
        (tautologicalCurve Y n β).1 ⟶ (tautologicalCurve Y n β).1 :=
      TauCeti.Stack.twoFiberProduct.lift q piUniv
        (fst ≫ liftStrongTrans.{1} (rSliceOf τ)) (snd ≫ RcurOf τ) (buildE τ)
    ∀ j T (ξ : ((degreeStableMapProperty Y n β).fullsubcategory.comp catULift.{1}).obj T),
      ∃ c : ((universalSections Y n β (σ j) ≫ rhoOf σ).app T).toFunctor.obj ξ ≅
          ((liftStrongTrans.{1} (rSliceOf σ) ≫ universalSections Y n β j).app T).toFunctor.obj ξ,
        HEq c.hom.fst (𝟙 (((liftStrongTrans.{1} (rSliceOf σ)).app T).toFunctor.obj ξ)) := by
  let := degreeStableMapProperty_isClosed Y n β
  intro S abs q piUniv rSliceOf RfamOf RcurOf mkEq mkEpi fst snd buildE rhoOf j T ξ
  let X := ((universalSections Y n β (σ j)).app T).toFunctor.obj ξ
  let W := ((universalSections Y n β j).app T).toFunctor.obj
    (((liftStrongTrans.{1} (rSliceOf σ)).app T).toFunctor.obj ξ)
  let r := ((liftStrongTrans.{1} (rSliceOf σ)).app T).toFunctor
  have hx := universalSections_identity_graph Y n β (σ j) T ξ
  have hy := universalSections_identity_graph Y n β j T (r.obj ξ)
  have hf : r.obj X.fst = W.fst := (congrArg r.obj hx.1).trans hy.1.symm
  exact twoFiberProduct_reindex_graph q piUniv (liftStrongTrans.{1} (rSliceOf σ))
    (RcurOf σ) (RfamOf σ) (mkEq σ) (mkEpi σ) T X W hf
    (universalSections_snd_reindex Y n β σ j T ξ) hx.2.1 hy.2.1 hx.2.2 rfl rfl
    ((reindex_forgetful_cell Y.structureMap n (degreeStableMapProperty Y n β) σ
      (fun T η hη => degreeStableMapProperty_reindex Y n β (T := T) η σ hη)).choose_spec T X.fst)
    ((reindex_projection_cell n σ).choose_spec T X.snd)

end HodgeAtoms.Stack
