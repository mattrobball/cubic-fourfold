module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_morphism_public.sliceExtensionActionGroupPoint
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.degreeStableMapStrictSliceAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory MonObj
open CategoricalPullback

namespace HodgeAtoms

universe u r















/-- The descended split-torus action morphism on `stableMapDMRealization Y n β`. -/
def torusStableMapDescendedActionMorphism (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    StackInGroupoids.Hom
      (groupSchemeActionProduct T.X (stableMapDMRealization Y n β)).X
      (stableMapDMRealization Y n β).X :=
  letI := degreeStableMapProperty_isClosed Y n β
  sliceExtensionActionMorphism (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β)
    (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β)
    (degreeStableMapStrictSliceAction Y T hT n β)


end HodgeAtoms
