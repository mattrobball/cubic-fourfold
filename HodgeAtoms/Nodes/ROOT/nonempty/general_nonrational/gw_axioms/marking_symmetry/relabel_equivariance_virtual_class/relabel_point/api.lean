module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.curve_reindex
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.curve_reindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.relabeling_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_target_morphism_public.universalTargetMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api.reindex

public section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Reindex all three entries of a tautological curve point, preserving its target value. -/
theorem exists_relabelTautologicalPoint
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (σ : Equiv.Perm (Fin n)) (T : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ)
    (x : (tautologicalCurve Y n β).1.obj T) :
    letI := degreeStableMapProperty_isClosed Y n β
    let r := markedMapReindexSliceApp Y.structureMap n (degreeStableMapProperty Y n β) σ
      (fun U η hη => degreeStableMapProperty_reindex Y n β (T := U) η σ hη) T
    let c := MarkedCurveSections.reindexCurveFunctor σ T.as.unop.left
    let b := MarkedCurveSections.reindexFibreFunctor σ T.as.unop.left
    let V := ((universalTargetMorphism Y n β).app T).toFunctor
    ∃ y : (tautologicalCurve Y n β).1.obj T, y.fst = r.obj x.fst ∧
      y.snd = c.obj x.snd ∧ HEq y.iso (b.mapIso x.iso) ∧ V.obj y = V.obj x := by
  letI := degreeStableMapProperty_isClosed Y n β
  let r := markedMapReindexSliceApp Y.structureMap n (degreeStableMapProperty Y n β) σ
    (fun U η hη => degreeStableMapProperty_reindex Y n β (T := U) η σ hη) T
  let c := MarkedCurveSections.reindexCurveFunctor σ T.as.unop.left
  let b := MarkedCurveSections.reindexFibreFunctor σ T.as.unop.left
  let y : (tautologicalCurve Y n β).1.obj T := ⟨r.obj x.fst, c.obj x.snd, b.mapIso x.iso⟩
  exact ⟨y, rfl, rfl, HEq.rfl, rfl⟩

end HodgeAtoms.Stack
