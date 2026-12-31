module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Geometry.Manifold.Complex
public import Mathlib.Geometry.Manifold.VectorBundle.Basic

@[expose] public section

open scoped Manifold ContDiff

/-- The core of a complex vector bundle, regarded as a real vector bundle by restricting the
scalars on its fibers and transition maps. -/
@[blueprint "def.def.def.ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.holomorphic_exterior_bundle.smooth_section_identification.concept_underlying_real_smooth_vector_bundle"]
noncomputable def HodgeAtoms.underlyingRealVectorBundleCore
    {E Y F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    [TopologicalSpace Y] (Z : VectorBundleCore ℂ Y F ι) :
    VectorBundleCore ℝ Y F ι := by
  refine {
    baseSet := Z.baseSet
    isOpen_baseSet := Z.isOpen_baseSet
    indexAt := Z.indexAt
    mem_baseSet_at := Z.mem_baseSet_at
    coordChange := fun i j b => ContinuousLinearMap.restrictScalars ℝ (Z.coordChange i j b)
    coordChange_self := ?_
    continuousOn_coordChange := ?_
    coordChange_comp := ?_ }
  · intro i b hb v
    change Z.coordChange i i b v = v
    exact Z.coordChange_self i b hb v
  · intro i j
    exact
      (ContinuousLinearMap.restrictScalarsIsometry ℂ F F ℝ ℝ).continuous.comp_continuousOn
        (Z.continuousOn_coordChange i j)
  · intro i j k b hb v
    change (Z.coordChange j k b) ((Z.coordChange i j b) v) = (Z.coordChange i k b) v
    exact Z.coordChange_comp i j k b hb v

end
