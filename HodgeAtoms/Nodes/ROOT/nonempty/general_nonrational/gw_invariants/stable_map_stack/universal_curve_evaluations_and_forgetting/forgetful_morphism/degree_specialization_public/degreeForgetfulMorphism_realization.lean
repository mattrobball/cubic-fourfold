module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty_isClosed
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension

universe u

namespace HodgeAtoms.Stack




/-- The domain before lifting hom universes is the slice whose extension defines the realization. -/
theorem degreeForgetfulMorphism_realization (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI := degreeStableMapProperty_isClosed Y n β
    (stableMapDMRealization Y n β).X.toSchPseudofunctor =
      sliceExtension (degreeStableMapProperty Y n β).fullsubcategory := by
  rfl



end HodgeAtoms.Stack
