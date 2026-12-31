module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_over
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_constant_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.smooth_over_fiberwise_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.scheme_stack_smooth_over
import HodgeAtoms.Blueprint.Attr
import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Finset
import Mathlib.Data.Finset.Functor
import Mathlib.Data.Finset.Grade
import Mathlib.Data.Finset.Interval
import Mathlib.Topology.List

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack

namespace HodgeAtoms

/-- The degree-zero three-pointed moduli stack is smooth over `Spec C`. -/
@[blueprint "degree_zero_three_point_smooth_moduli_smooth"]
theorem degreeZero_threePoint_smoothModuli_smooth (Y : SmoothProjectiveComplexVariety) :
    IsSmoothOver (stableMapDMRealization Y 3 0) := by
  let S := Spec (CommRingCat.of ℂ)
  let YStack : StackOver S := ⟨schemeStack Y.scheme, schemeStackMap Y.structureMap⟩
  have hY : IsSmoothOver YStack :=
    schemeStack_smoothOver Y.structureMap (by infer_instance)
  obtain ⟨constant, hEq, _, _⟩ := degreeZero_threePoint_constantFamily Y
  exact IsSmoothOver.ofFiberwiseEquiv constant hEq hY

end HodgeAtoms
