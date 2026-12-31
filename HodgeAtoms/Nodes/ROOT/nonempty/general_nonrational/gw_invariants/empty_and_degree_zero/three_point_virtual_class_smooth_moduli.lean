module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_virtual_class_smooth_moduli_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_virtual_class_smooth_moduli_dimension

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack

namespace HodgeAtoms

/-- The degree-zero three-pointed moduli stack is smooth of the target's dimension. -/
@[blueprint "degree_zero_three_point_smooth_moduli"]
theorem degreeZero_threePoint_smoothModuli (Y : SmoothProjectiveComplexVariety) :
    let hd := Smooth.exists_smoothOfRelativeDimension Y.structureMap
    let d := hd.choose
    SmoothAlgebraicStackOfDimension (stableMapDMRealization Y 3 0) (d : ℤ) := by
  intro hd d
  have hAlg : IsAlgebraicStack (stableMapDMRealization Y 3 0).X :=
    (stableMapDMRealization_properties.{0} Y 3 0).2.1
  have hSmooth : IsSmoothOver (stableMapDMRealization Y 3 0) :=
    degreeZero_threePoint_smoothModuli_smooth Y
  have hDim : ∀ x : GeometricPoint (stableMapDMRealization Y 3 0).X,
      HasDimensionAt (stableMapDMRealization Y 3 0) x (d : ℤ) :=
    degreeZero_threePoint_smoothModuli_dimension Y
  exact ⟨hAlg, hSmooth, hDim⟩

end HodgeAtoms
