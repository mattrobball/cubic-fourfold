module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_represented
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.curve_cycle_decomposition

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_stable_extension
import HodgeAtoms.Nodes.def.stack_layer.marked_map_slice_pseudofunctor.api

public section

open AlgebraicGeometry CategoryTheory Opposite
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward
open HodgeAtoms.Stack

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
set_option backward.isDefEq.respectTransparency false

/-- The descended integral degree computes the degree on every complex fibre. -/
theorem degreeStableMapProperty_fibreDegree (Y : SmoothProjectiveComplexVariety)
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {n : ℕ} {U : Over S} (s : ComplexPoint U) (ξ : MarkedMapObject Y.structureMap U.hom n)
    (hx : (degreeStableMapProperty Y n β).prop ⟨op U⟩ ξ) :
    markedMapFibreDegree Y.scheme Y.structureMap n ((markedMapPull Y.structureMap n s).obj ξ) = β := by
  let A := Over.mk (𝟙 S)
  let : LocallyOfFiniteType A.hom := inferInstanceAs (LocallyOfFiniteType (𝟙 S))
  let : QuasiCompact A.hom := inferInstanceAs (QuasiCompact (𝟙 S))
  let η := ((markedMapSlicePseudofunctor Y.structureMap n).map s.op.toLoc).toFunctor.obj ξ
  have hη : (degreeStableMapProperty Y n β).prop ⟨op A⟩ η :=
    (degreeStableMapProperty_isClosed Y n β).map_obj hx s.op.toLoc
  have hdeg : finiteTypeHomologicalDegreeOpen Y.scheme Y.structureMap n A η β = ⊤ :=
    Eq.mp (congrFun ((arbitraryBaseStableMapHomologicalDegreeSubstack_baseChange.{0}
      Y n).2.1 A β) η) (degreeStableMapProperty_degree hη)
  rw [← markedMapSlicePseudofunctor_map_obj]
  exact (seidelPointDegree Y.over η β).mp (congrArg (fun W : A.left.Opens => (W : Set A.left)) hdeg)

/-- Recover the original numerical label of a family from the label after
inclusion, requiring injectivity only on effective numerical classes. -/
theorem representedClass_of_inclusion (Y B : SmoothProjectiveComplexVariety)
    (f : Y.over ⟶ B.over) [IsClosedImmersion f.left]
    (ι : effectiveNumericalCurveClasses Y.structureMap →+
      effectiveNumericalCurveClasses B.structureMap) (hi : Function.Injective ι)
    (he : ∀ d : effectiveNumericalCurveClasses Y.structureMap, properNumericalCurvePushforward f.left f.w d.val = (ι d).val)
    (d : effectiveNumericalCurveClasses Y.structureMap)
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {n : ℕ} {U : Over S} (s : ComplexPoint U) (ξ : MarkedMapObject Y.structureMap U.hom n)
    (hx : (degreeStableMapProperty Y n β).prop ⟨op U⟩ ξ)
    (h : IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map f) β ∈
      representedStableMapHomologyClasses B.over (ι d)) :
    β ∈ representedStableMapHomologyClasses Y.over d := by
  let A := Over.mk (𝟙 S)
  let : LocallyOfFiniteType A.hom := inferInstanceAs (LocallyOfFiniteType (𝟙 S))
  let : QuasiCompact A.hom := inferInstanceAs (QuasiCompact (𝟙 S))
  let η := ((markedMapSlicePseudofunctor Y.structureMap n).map s.op.toLoc).toFunctor.obj ξ
  have hη : (degreeStableMapProperty Y n β).prop ⟨op A⟩ η :=
    (degreeStableMapProperty_isClosed Y n β).map_obj hx s.op.toLoc
  let F : GenusZeroStableMap Y.over n β A :=
    ⟨⟨η,degreeStableMapProperty_stable hη⟩,(seidelPointDegree Y.over η β).mpr
      (by rw [show η = _ from markedMapSlicePseudofunctor_map_obj Y.structureMap n s ξ]
          exact degreeStableMapProperty_fibreDegree Y s ξ hx)⟩
  let c : effectiveNumericalCurveClasses Y.structureMap :=
    ⟨_,markedMapPointImageCycle_mem_effective Y.structureMap n η⟩
  have hc : β ∈ representedStableMapHomologyClasses Y.over c := ⟨n,F,rfl⟩
  obtain ⟨m,G,hG⟩ := representedClass_inclusion Y B f c (ι c) (he c) hc
  have hcd : c = d :=
    hi (Subtype.ext (hG.symm.trans (quotient_mk_markedMapPointImageCycle_eq B (ι d) G h)))
  exact hcd ▸ hc

end HodgeAtoms
