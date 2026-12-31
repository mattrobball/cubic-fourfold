module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_marked_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.slice_comparison_unique
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_stable_range.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_sections_public.universalSections.api
public import HodgeAtoms.Nodes.«def».stack_layer.unlift_lift_iso
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_unlift_strong_trans
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.coherent_slice_comparison_comp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.coherent_slice_comparison_id
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_retraction.api

public section

open CategoryTheory AlgebraicGeometry Opposite Bicategory
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- The composite of a marked section `σ_i : M_{0,n}(Y, β) → M_{0,n+1}(Y, β)` with the
first-marking forgetful morphism `q` is 2-isomorphic to the identity on the underlying stack in
groupoids of `M_{0,n}(Y, β)`. -/
theorem forgettingSection_retraction_iso
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n) (i : Fin n)
    (s : ForgettingMarkedSection Y n β hStable i) :
    let M := stableMapDMRealization Y n β
    let M' := stableMapDMRealization Y (n + 1) β
    let q := (actualStabilizationStableRange Y n β hStable).2.val.2.1
    let σ' : M.X.toSchPseudofunctor ⟶ M'.X.toSchPseudofunctor := s.hom.left
    let q' : M'.X.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor := q.left
    Nonempty (σ' ≫ q' ≅ 𝟙 M.X.toSchPseudofunctor) := by
  letI := degreeStableMapProperty_isClosed Y n β
  letI := degreeStableMapProperty_isClosed Y (n + 1) β
  let Mn := (degreeStableMapProperty Y n β).fullsubcategory
  let Mn1 := (degreeStableMapProperty Y (n + 1) β).fullsubcategory
  let d := (actualStabilizationStableRange Y n β hStable).2.val
  obtain ⟨θe, hCohQ⟩ :=
    actualStabilizationStableRange_theta_and_coherent Y n β hStable
      d.1 d.2.1 d.2.2.1 rfl rfl rfl
  obtain ⟨σSlice, ⟨hLift⟩, hsCoh⟩ := s.isLift
  have iso5 : liftStrongTrans.{1} σSlice ≫ liftStrongTrans.{1} d.1 ≅
      𝟙 (Mn.comp catULift.{1}) :=
    Bicategory.whiskerLeftIso (liftStrongTrans.{1} σSlice) θe.symm ≪≫
      (Bicategory.associator (liftStrongTrans.{1} σSlice) d.2.2.1
        (tautologicalCurve Y n β).2).symm ≪≫
      Bicategory.whiskerRightIso hLift (tautologicalCurve Y n β).2 ≪≫
      eqToIso (universalSections_comp_proj Y n β i)
  have eσ' : Nonempty (unliftStrongTrans.{1} (liftStrongTrans.{1} σSlice) ≅ σSlice) :=
    nonempty_unliftStrongTrans_liftStrongTrans_iso σSlice
  have ed' : Nonempty (unliftStrongTrans.{1} (liftStrongTrans.{1} d.1) ≅ d.1) :=
    nonempty_unliftStrongTrans_liftStrongTrans_iso d.1
  have e0' : Nonempty (unliftStrongTrans.{1} (liftStrongTrans.{1} (𝟙 Mn)) ≅ 𝟙 Mn) :=
    nonempty_unliftStrongTrans_liftStrongTrans_iso (𝟙 Mn)
  obtain ⟨eσ⟩ := eσ'
  obtain ⟨ed⟩ := ed'
  obtain ⟨e0⟩ := e0'
  have hUnlift := unliftStrongTransIso iso5
  have hv : unliftStrongTrans.{1}
        (liftStrongTrans.{1} σSlice ≫ liftStrongTrans.{1} d.1) =
      unliftStrongTrans.{1} (liftStrongTrans.{1} σSlice) ≫
        unliftStrongTrans.{1} (liftStrongTrans.{1} d.1) :=
    unliftStrongTrans_vcomp (liftStrongTrans.{1} σSlice) (liftStrongTrans.{1} d.1)
  have hprod : (unliftStrongTrans.{1} (liftStrongTrans.{1} σSlice) ≫
        unliftStrongTrans.{1} (liftStrongTrans.{1} d.1)) ≅
      unliftStrongTrans.{1} (𝟙 (Mn.comp catULift.{1})) :=
    (eqToIso hv).symm ≪≫ hUnlift
  have hsrc : (unliftStrongTrans.{1} (liftStrongTrans.{1} σSlice) ≫
        unliftStrongTrans.{1} (liftStrongTrans.{1} d.1)) ≅ σSlice ≫ d.1 :=
    Bicategory.whiskerRightIso eσ (unliftStrongTrans.{1} (liftStrongTrans.{1} d.1)) ≪≫
      Bicategory.whiskerLeftIso σSlice ed
  have hid : liftStrongTrans.{1} (𝟙 Mn) = 𝟙 (Mn.comp catULift.{1}) := rfl
  have e0Lifted : unliftStrongTrans.{1} (𝟙 (Mn.comp catULift.{1})) ≅ 𝟙 Mn :=
    (eqToIso (congrArg (fun η => unliftStrongTrans.{1} η) hid.symm)).trans e0
  have isoSlice : σSlice ≫ d.1 ≅ 𝟙 Mn :=
    hsrc.symm ≪≫ hprod ≪≫ e0Lifted
  have hcompCoh : IsCoherentSliceComparison
      (degreeForgetfulMorphism_realization Y n β)
      (degreeForgetfulMorphism_realization Y n β)
      (σSlice ≫ d.1) (s.hom.left ≫ d.2.1.left) :=
    IsCoherentSliceComparison.comp hsCoh hCohQ
  have hidCoh : IsCoherentSliceComparison
      (degreeForgetfulMorphism_realization Y n β)
      (degreeForgetfulMorphism_realization Y n β)
      (𝟙 Mn) (𝟙 (stableMapDMRealization Y n β).X.toSchPseudofunctor) :=
    IsCoherentSliceComparison.idAll
  exact iso_of_isCoherentSliceComparison
    (degreeForgetfulMorphism_realization Y n β)
    (degreeForgetfulMorphism_realization Y n β)
    isoSlice hcompCoh hidCoh
  -- target expects the composite using the chosen `d`

end HodgeAtoms.Stack
