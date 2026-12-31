module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization
public import HodgeAtoms.Nodes.«def».stack_layer.dimension_at_geometric_point
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_constant_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_virtual_class_smooth_moduli_dimension.fiberwise_equiv_preserves_dimension_at
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_virtual_class_smooth_moduli_dimension.smooth_scheme_stack_has_dimension_at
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

/-- The degree-zero three-pointed moduli stack has dimension `d` at every geometric point. -/
@[blueprint "degree_zero_three_point_smooth_moduli_dimension"]
theorem degreeZero_threePoint_smoothModuli_dimension (Y : SmoothProjectiveComplexVariety) :
    let hd := Smooth.exists_smoothOfRelativeDimension Y.structureMap
    let d := hd.choose
    ∀ x : GeometricPoint (stableMapDMRealization Y 3 0).X,
      HasDimensionAt (stableMapDMRealization Y 3 0) x (d : ℤ) := by
  intro hd d
  let S := Spec (CommRingCat.of ℂ)
  let YStack : StackOver S := schemeOverStack (Over.mk Y.structureMap)
  let M : StackOver S := stableMapDMRealization Y 3 0
  obtain ⟨constant, he, _, _⟩ := degreeZero_threePoint_constantFamily Y
  have hY : ∀ x : GeometricPoint YStack.X, HasDimensionAt YStack x (d : ℤ) := by
    simpa [S, YStack, d] using
      (smoothSchemeStack_hasDimensionAt Y.structureMap hd.choose_spec)
  exact hasDimensionAt_of_isFiberwiseEquiv (S := S) (X := YStack) (Y := M)
    constant he hY

end HodgeAtoms
