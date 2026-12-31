module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.arbitrary_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.total_proj
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import TauCeti.CategoryTheory.EquivalenceRelation

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension

universe u

namespace HodgeAtoms.Stack


theorem degreeStableMapProperty_isClosed (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    (degreeStableMapProperty Y n β).IsClosedUnderMapObj := by
  exact ((arbitraryBaseStableMapHomologicalDegreeSubstack_baseChange.{0} Y n).1 β).choose_spec.2.2





end HodgeAtoms.Stack
