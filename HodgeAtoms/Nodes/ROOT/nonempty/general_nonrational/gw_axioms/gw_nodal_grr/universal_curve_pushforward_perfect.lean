module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.resolution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.chern
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.rank
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.weights
import HodgeAtoms.Nodes.«def».chow.stack_points_empty_of_no_geometric_point
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.scheme_point_object
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.degree_condition_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty_isClosed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.chern.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.rank.geometric_point

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- A nonempty stable-map stack has a geometric test point of class `β`: for a geometric
point `pt` of `M = M_{0,n}(Y, β)`, there is an `n`-marked genus-zero stable map of
homological degree `β` over `Spec pt.K`, represented by the object classified by `pt`. -/
private theorem stableMapDMRealization_nonempty_exists_geometric_point
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hne : Nonempty (StackPoints (stableMapDMRealization Y n β).X)) :
    let both : (markedMapSlicePseudofunctor Y.structureMap n).ObjectProperty :=
      markedStableMapDegreeObjectProperty Y.structureMap n β
    letI : both.IsClosedUnderMapObj := degreeStableMapProperty_isClosed Y n β
    ∃ (pt : GeometricPoint (stableMapDMRealization Y n β).X)
      (g : Spec (.of pt.K) ⟶ Spec (.of ℂ))
      (ξ : (markedMapSlicePseudofunctor Y.structureMap n).obj ⟨op (Over.mk g)⟩)
      (x : (stableMapDMRealization Y n β).X.toSchPseudofunctor.obj ⟨op (Spec (.of pt.K))⟩),
      (degreeStableMapProperty Y n β).prop ⟨op (Over.mk g)⟩ ξ ∧
      homologicalDegreeSubstackCondition Y.scheme Y.structureMap n (Over.mk g) ξ β ∧
      (stableMapDMRealization Y n β).str x = g ∧
      (schemePointObject pt.point).fiber = x ∧
      ∃ v : both.fullsubcategory.obj ⟨op (Over.mk g)⟩,
        v.obj = ξ ∧ (inclFibre (F := both.fullsubcategory) (Spec (.of pt.K)) g).obj v = x := by
  obtain ⟨p⟩ := hne
  have hpt : Nonempty (GeometricPoint (stableMapDMRealization Y n β).X) := by
    by_contra hNo
    have hEmpty := stackPoints_isEmpty_of_not_nonempty_geometricPoint
      (stableMapDMRealization Y n β).X hNo
    exact hEmpty.false p
  obtain ⟨pt⟩ := hpt
  let x : (stableMapDMRealization Y n β).X.toSchPseudofunctor.obj
      ⟨op (Spec (.of pt.K))⟩ := (schemePointObject pt.point).fiber
  let g : Spec (.of pt.K) ⟶ Spec (.of ℂ) := (stableMapDMRealization Y n β).str x
  obtain ⟨v, hv⟩ := (((stableMapDMRealization_properties.{0} Y n β).1 (Spec (.of pt.K)) g).2 x).mp rfl
  haveI := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smoothProjectiveComplexVariety_isGrothendieckProjective Y
  refine ⟨pt, g, v.obj, x, v.property, ?_, rfl, rfl, v, rfl, hv⟩
  exact (homologicalDegreeSubstackCondition_iff Y.scheme Y.structureMap n
    (Over.mk g) v.obj β).mpr (degreeStableMapProperty_degree v.property)

/-- The rank of any universal index on a nonempty stable-map stack is computed
on one geometric fibre, independently of the other pushforward properties. -/
theorem universalCurvePushforwardRank_holds (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hne : Nonempty (StackPoints (stableMapDMRealization Y n β).X))
    (U : StableMapUniversalCurve Y n β) :
    ∀ (r : ℕ) (V : FiniteLocallyFreeSheaf.FixedRank Y.scheme r),
      UniversalCurvePushforwardRank Y n β U r V := by
  obtain ⟨pt, g, ξ, x, _, hdeg, _, hx, v, hv, hi⟩ :=
    stableMapDMRealization_nonempty_exists_geometric_point Y n β hne
  exact universalCurvePushforwardRank_of_geometricPoint Y n β U pt.K g ξ hdeg pt.point
    v hv (hi.trans hx.symm)

end HodgeAtoms.Stack
