module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_point_chart.model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation.api
import HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns.absolute_relabel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_point_chart.slice_inclusion_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_point_chart.tautological_family

/-!
# Chart points for the stack of stable maps

The curve of a stable map with a point on it is presented by the chosen universal curve of the
stack of stable maps, so the charts of the stack have chart points.
-/

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open AlgebraicTopology.Singular HodgeAtoms.Nodes.Concepts
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

/-- The charts of the stack of stable maps have chart points on the chosen universal curve. -/
theorem stableMap_pointSectionCharts (V : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint V.over))
    [hDclosed : (degreeStableMapProperty V n β).IsClosedUnderMapObj]
    (hM : IsDeligneMumford (stableMapDMRealization V n β).X)
    (P : StableMapMarkedCotangentPresentation V n β hM) (i : Fin n)
    (g : (stableMapDMRealization V n β).X.toSchPseudofunctor ⟶ markedCurveStack n)
    (j : (degreeStableMapProperty V n β).fullsubcategory ⟶
      ((Over.forget (Spec (CommRingCat.of ℂ))).op.toPseudofunctor).comp
        (stableMapDMRealization V n β).X.toSchPseudofunctor)
    (hj : IsSliceInclusion.{1,0,0,1} (degreeStableMapProperty V n β).fullsubcategory j)
    (hg : Nonempty (liftStrongTrans.{1}
        (j ≫ ((Over.forget (Spec (CommRingCat.of ℂ))).op.toPseudofunctor).whiskerLeft g) ≫
        markedCurveStackLiftToFamilies n (Spec (CommRingCat.of ℂ)) ≅
        degreeForgetfulMorphism V n β)) :
    Nonempty (pointSectionCharts P.π (P.σ i) i g) := by
  obtain ⟨F₀, hF₀⟩ := exists_tautologicalCurve_sectionFamily V n β
  obtain ⟨κ₀, hκ₀b, hκ₀⟩ := hF₀ i
  exact pointSectionCharts_of_sliceInclusion i
    (M₀ := (degreeStableMapProperty V n β).fullsubcategory) (U₀ := (tautologicalCurve V n β).1)
    (tautologicalCurve V n β).2 (universalSections V n β i)
    (degreeForgetfulMorphism V n β) F₀ κ₀ hκ₀b hκ₀
    (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} V n β)
    (HilbertGraph.homologicalDegreeComponent_isStack.{0} V n β)
    P.π (P.σ i) g j P.iM hj P.isSliceInclusion_iM P.jM P.exists_jM_iso_liftStrongTrans
    P.iU P.isSliceInclusion_iU P.eU P.eU_isEquivalence P.projection_on_slice
    (P.sections_on_slice i) hg

end HodgeAtoms.Stack
