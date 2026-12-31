module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.is_fundamental_rational_class

import HodgeAtoms.Nodes.def.first_chern_operation_dm_stacks.stack_top_is_closed_substack
import HodgeAtoms.Nodes.Concepts.smooth_closed_substack_isIso_of_surjective_points
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

@[blueprint "stack_smooth_fundamental_rational_class"]
theorem exists_fundamentalRationalClass_of_smooth
    {K : Type u} [Field K] {X : StackOver (Spec (CommRingCat.of K))} {d : ℤ}
    (hX : IsSeparatedDMFiniteType X)
    (smooth : SmoothAlgebraicStackOfDimension X d) :
    ∃ c, IsFundamentalRationalClass X hX d c := by
  classical
  rcases smooth with ⟨_, hSmooth, _⟩
  rcases top_isClosedSubstack X.X with ⟨W, hW⟩
  refine ⟨closedSubstackFundamentalChowClass X hX W d, ?_⟩
  refine ⟨W, ?_, ?_, rfl⟩
  · letI : IsReduced (Spec (CommRingCat.of K)) := by infer_instance
    apply smooth_closedSubstack_isIso_of_surjective_pointsMap hSmooth W
    intro p
    refine Quot.inductionOn p ?_
    intro q
    refine ⟨Quot.mk _ ⟨q.S, q.isSpecOfField, ⟨q.x, ?_⟩⟩, ?_⟩
    · rw [hW]
      trivial
    · simp [ClosedSubstack.pointsMap, Quot.map]
      rfl
  · have hCycle := closedSubstackFundamentalCycle_existsUnique X hX W d
    exact hCycle.exists.choose_spec

end HodgeAtoms.Stack
