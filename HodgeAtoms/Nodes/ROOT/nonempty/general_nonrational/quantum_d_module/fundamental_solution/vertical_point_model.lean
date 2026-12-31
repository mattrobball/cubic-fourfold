module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_section_models.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_point_chart.stable

public noncomputable section
open Opposite CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack AlgebraicTopology.Singular HodgeAtoms.Nodes.Concepts
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- The universal section comparison is natural for the given classifier on all affine presentations. -/
theorem Stack.stableMapPointSectionChartModel_exists (V : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint V.over))
    [hDclosed : (degreeStableMapProperty V n β).IsClosedUnderMapObj]
    (hM : IsSeparatedDMFiniteType (stableMapDMRealization V n β)) (i : Fin n)
    (g : (stableMapDMRealization V n β).X.toSchPseudofunctor ⟶ markedCurveStack n)
    (j : (degreeStableMapProperty V n β).fullsubcategory ⟶
      ((Over.forget (Spec (CommRingCat.of ℂ))).op.toPseudofunctor).comp
        (stableMapDMRealization V n β).X.toSchPseudofunctor)
    (hj : IsSliceInclusion.{1,0,0,1} (degreeStableMapProperty V n β).fullsubcategory j)
    (hg : Nonempty (liftStrongTrans.{1}
        (j ≫ ((Over.forget (Spec (CommRingCat.of ℂ))).op.toPseudofunctor).whiskerLeft g) ≫
        markedCurveStackLiftToFamilies n (Spec (CommRingCat.of ℂ)) ≅
        degreeForgetfulMorphism V n β))
    : let p := chosenStableMapMarkedCotangentPresentation V n β hM.1
      Nonempty (pointSectionChartModel hM.1 i g (stackSectionCotangentModule hM.1 p.hU p.π (p.σ i))) := by
  intro p
  exact (stableMap_pointSectionCharts V n β hM.1 p i g j hj hg).map
    (pointSectionChartModel_of_charts hM.1 p.hU p.π (p.σ i) i g)

end HodgeAtoms
