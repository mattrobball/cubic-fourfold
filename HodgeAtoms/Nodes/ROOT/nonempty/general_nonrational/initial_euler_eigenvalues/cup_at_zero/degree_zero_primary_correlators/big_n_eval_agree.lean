module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.single_marking_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.cup_at_zero.degree_zero_primary_correlators.big_n_eval_agree.all_from_adjacent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.cup_at_zero.degree_zero_primary_correlators.big_n_eval_agree.degree_zero_family_map_factors_through_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.cup_at_zero.degree_zero_primary_correlators.big_n_eval_agree.single_marking_evaluations_equal_of_factorization
import HodgeAtoms.Blueprint.Attr

public section

open CategoryTheory AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped DirectSum

namespace HodgeAtoms

/-- For degree zero, all single evaluations agree: every degree-zero stable map is constant,
so all markings land at the same point of `Y`. -/
@[blueprint "ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.cup_at_zero.degree_zero_primary_correlators.big_n_eval_agree"]
theorem big_n_eval_agree (Y : SmoothProjectiveComplexVariety) (n : ℕ) (hn : 3 < n) :
    ∀ (i j : Fin n),
      singleMarkingEvaluation Y n (0 : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) i =
        singleMarkingEvaluation Y n (0 : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) j := by
  intro i j
  have hadj : ∀ (i : Fin n) (hi : i.val + 1 < n),
      singleMarkingEvaluation Y n
          (0 : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) i =
        singleMarkingEvaluation Y n
          (0 : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
          ⟨i.val + 1, hi⟩ := by
    intro i hi
    apply Over.OverMorphism.ext
    apply Stack.strongTrans_eq_of_pt
    intro T η
    letI := degreeStableMapProperty_isClosed Y n 0
    let F := (degreeStableMapProperty Y n 0).fullsubcategory
    change (HodgeAtoms.Nodes.«def».stack_layer.slice_extension.totalProj F).Fiber T at η
    rcases η with ⟨⟨B, fam⟩, hB⟩
    change B.left = T at hB
    subst hB
    obtain ⟨y, hy, hfactor⟩ := degreeZeroFamilyMapFactorsThroughBase
      Y n B fam.obj fam.property.1
    exact singleMarkingEvaluationsEqualOfFactorization
      Y n 0 B fam y hy hfactor i ⟨i.val + 1, hi⟩
  exact bigNEvalAllFromAdjacent
    (fun k => singleMarkingEvaluation Y n
      (0 : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) k)
    hadj i j

end HodgeAtoms
