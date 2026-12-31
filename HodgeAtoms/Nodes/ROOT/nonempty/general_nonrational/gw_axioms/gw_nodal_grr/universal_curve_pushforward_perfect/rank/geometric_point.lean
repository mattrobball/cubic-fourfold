module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.rank
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.scheme_point_object
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty_isClosed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.rank.point_relation

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift.geometric_fibre.api

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- A geometric point represented by a degree-β stable map suffices to compute
the rank of every universal index, including when there are no markings. -/
theorem universalCurvePushforwardRank_of_geometricPoint
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (U : StableMapUniversalCurve Y n β)
    (K : Type) [Field K] [IsAlgClosed K]
    (g : Spec (.of K) ⟶ Spec (.of ℂ))
    (ξ : (markedMapSlicePseudofunctor Y.structureMap n).obj ⟨op (Over.mk g)⟩)
    (hdeg : homologicalDegreeSubstackCondition Y.scheme Y.structureMap n (Over.mk g) ξ β)
    (x : StackInGroupoids.Hom (schemeStack (Spec (.of K))) (stableMapDMRealization Y n β).X) :
    letI := degreeStableMapProperty_isClosed Y n β
    let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
    ∀ (v : M₀.obj ⟨op (Over.mk g)⟩), v.obj = ξ →
      (inclFibre (F := M₀) (Spec (.of K)) g).obj v = (schemePointObject x).fiber →
      ∀ (r : ℕ) (V : FiniteLocallyFreeSheaf.FixedRank Y.scheme r),
        UniversalCurvePushforwardRank Y n β U r V := by
  have := degreeStableMapProperty_isClosed Y n β
  intro M₀ v hv hinc
  obtain ⟨Rel, ex, uniq, congr, inj, res, surj, hov, eval⟩ :=
    exists_pointRelation_of_geometricPoint Y n β U K g ξ x v hv hinc
  exact universalCurvePushforwardRank_of_pointRelation Y n β U K g ξ hdeg x
    Rel ex uniq congr inj res surj hov eval

end HodgeAtoms.Stack
