module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.scheme_stack_smooth_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_virtual_class_smooth_moduli_dimension.smooth_scheme_stack_has_dimension_at
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import Mathlib.CategoryTheory.Countable
public import Mathlib.Data.Int.Interval

@[expose] public section

open CategoryTheory AlgebraicGeometry
open HodgeAtoms.Stack

namespace HodgeAtoms

@[blueprint "represented_evaluation_open_geometry_scheme_stack_smooth"]
theorem representedEvaluationOpenGeometrySchemeStackSmooth
    {k : Type} [Field k] {T : Scheme.{0}}
    (f : T ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 6 f] :
    SmoothAlgebraicStackOfDimension
      (⟨schemeStack T, schemeStackMap f⟩ : StackOver (Spec (CommRingCat.of k))) 6 := by
  have hAlgebraic : IsAlgebraicStack (schemeStack T) := by
    exact (schemeStack_isDeligneMumford T).isAlgebraicStack
  have hSmooth : IsSmoothOver
      (⟨schemeStack T, schemeStackMap f⟩ : StackOver (Spec (CommRingCat.of k))) := by
    exact schemeStack_smoothOver f (SmoothOfRelativeDimension.smooth 6 f)
  have hDimension : ∀ x : GeometricPoint (schemeStack T),
      HasDimensionAt
        (⟨schemeStack T, schemeStackMap f⟩ : StackOver (Spec (CommRingCat.of k))) x 6 := by
    exact smoothSchemeStack_hasDimensionAt f inferInstance
  exact ⟨hAlgebraic, hSmooth, hDimension⟩

end HodgeAtoms
