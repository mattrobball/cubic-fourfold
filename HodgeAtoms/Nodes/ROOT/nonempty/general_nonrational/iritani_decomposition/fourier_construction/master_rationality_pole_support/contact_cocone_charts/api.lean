module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_spaces
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_chow_stack
public import HodgeAtoms.Nodes.Concepts.action_quotient_underlying_test_marking
public import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.IsStableMapQuotientMarkedLine.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_label_fibre
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_section_chart_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_section_charts.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_cocone_sections.api
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.line_reindex.curve_forgetting_reindex
import all HodgeAtoms.Nodes.«def».stack_layer.torsor_quotient_cocone_descent_map.helpers
import all HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction_public.restrictGroupHom
import all HodgeAtoms.Nodes.Concepts.stable_map_labelled_curve_forgetting.witness

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open AlgebraicTopology.Singular TauCeti.AlgebraicGeometry MarkedCurveSections Limits
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
theorem contact_cocone_charts
    (X : SmoothProjectiveComplexVariety) [ModObj (T).X X.over] (hT : IsSplitTorusOver T)
    (n : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint X.over)) :
    let X₀ := stableMapEquivariantChowStack X T hT n β (𝟙 T)
    let H := stackActionQuotientSlicePresentation T X₀.stack X₀.action
    let W := sliceExtensionTotalComparison H.1 ⋙ H.2.val.functor
    letI := degreeStableMapProperty_isClosed X n β
    let A := degreeStableMapCoherentAction X T hT n β
    let C := prestableCurveStack n S
    let c := (stableMapLabelledCurveForgetting X T hT n β).choose
    ∀ (hC : (∀ U : (Over S)ᵒᵖ, IsGroupoid (C.obj ⟨U⟩)) ∧ C.IsStack (Scheme.fppfTopology.over S))
      (d : H.1 ⟶ C) (b : (sliceExtension H.1) ⟶ markedCurveStack n),
      IsTorsorQuotientCoconeEvaluation (𝟙 T) X₀.stack (⟨C, hC⟩ : FppfSliceStack S) A c d →
      ∀ (i : H.1 ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension H.1)),
      IsSliceInclusion.{1,0,0,1} H.1 i →
      (i ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft b ≅ d) →
    let B := Pseudofunctor.CoGrothendieck.map b
    let χ := (actionQuotientUnderlyingTestMarking T X₀.stack X₀.action).val
    ContactSectionCharts T X.over W B χ.app (fun y r => (coherentEquivariantMap_at T X₀.action
      ((torsorTotalSpace T).obj (W.obj y).base) (W.obj y).base.base r (W.obj y).fiber).obj) := by
  dsimp only
  intro hC d b hc i hi he
  letI := degreeStableMapProperty_isClosed X n β
  have hw := stableMapLabelledCurveForgetting_choose_eq_witness X T hT n β
  rw [hw] at hc
  let X₀ := stableMapEquivariantChowStack X T hT n β (𝟙 T)
  let H := stackActionQuotientSlicePresentation T X₀.stack X₀.action
  exact contact_section_charts X T hT n β hC (sliceExtensionTotalComparison H.1 ⋙ H.2.val.functor)
    (Pseudofunctor.CoGrothendieck.map b) (actionQuotientUnderlyingTestMarking T X₀.stack X₀.action).val.app
    (contact_cocone_sections (𝟙 T) (stableMapEquivariantChowStack X T hT n β (𝟙 T)).stack
      (degreeStableMapCoherentAction X T hT n β) (markedCurveStack n) hC
      (stableMapLabelledCurveForgettingWitness X T hT n β) d b hc i hi he)

end HodgeAtoms.Stack
