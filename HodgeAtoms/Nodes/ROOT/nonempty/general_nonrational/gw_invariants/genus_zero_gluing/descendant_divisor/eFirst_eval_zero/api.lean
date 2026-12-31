module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_stable_range
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.stabilization_projection

public section

open CategoryTheory AlgebraicGeometry Opposite Bicategory
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

/-- The chosen stable-range stabilization in degree `n + 1` supplies a contraction
transformation together with the two identifications needed for the zeroth evaluation
comparison at `n + 1`. -/
theorem actualStabilizationStableRange_eFirst_eval_zero_components
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n + 1) β
    ∃ ρ : (universalCurveEvaluationsAndForgetting Y (n + 1) β).1.1 ⟶
        (universalCurveEvaluationsAndForgetting Y n β).1.1,
      Nonempty ((actualStabilizationStableRange Y n β hStable).2.val.2.2.1 ≅
        universalSections Y (n + 1) β 0 ≫ ρ) ∧
      Nonempty (ρ ≫ universalTargetMorphism Y n β ≅
        universalTargetMorphism Y (n + 1) β) := by
  letI := degreeStableMapProperty_isClosed Y n β
  letI := degreeStableMapProperty_isClosed Y (n + 1) β
  have spec := (actualStabilizationStableRange Y n β hStable).2.property
  generalize (actualStabilizationStableRange Y n β hStable).2.val = d at spec
  rw [actualStabilizationStableRange_spec] at spec
  unfold actualStabilizationStableRangeSpec project7Spec at spec
  obtain ⟨ρ, θe, θρ, hbody⟩ := spec
  refine ⟨ρ, ?_, ?_⟩
  · obtain ⟨h⟩ := hbody.2.2.1
    exact ⟨h⟩
  · exact hbody.2.2.2.2.2.1

set_option backward.isDefEq.respectTransparency false in
/-- The slice-level comparison from the stable-range stabilization composed with the universal
target morphism at `n` is isomorphic to the zeroth evaluation morphism at `n + 1`. -/
theorem actualStabilizationStableRange_eFirst_eval_zero
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n + 1) β
    let eFirst := (actualStabilizationStableRange Y n β hStable).2.val.2.2.1
    Nonempty (eFirst ≫ universalTargetMorphism Y n β ≅ evaluationMorphisms Y (n + 1) β 0) := by
  letI := degreeStableMapProperty_isClosed Y n β
  letI := degreeStableMapProperty_isClosed Y (n + 1) β
  change Nonempty ((actualStabilizationStableRange Y n β hStable).2.val.2.2.1 ≫
    universalTargetMorphism Y n β ≅ evaluationMorphisms Y (n + 1) β 0)
  obtain ⟨ρ, hFirst, hEval⟩ :=
    actualStabilizationStableRange_eFirst_eval_zero_components Y n β hStable
  obtain ⟨hFirst⟩ := hFirst
  obtain ⟨hEval⟩ := hEval
  let S := universalSections Y (n + 1) β 0
  let i1 : (actualStabilizationStableRange Y n β hStable).2.val.2.2.1 ≫
        universalTargetMorphism Y n β ≅
      (S ≫ ρ) ≫ universalTargetMorphism Y n β :=
    Bicategory.whiskerRightIso hFirst (universalTargetMorphism Y n β)
  let i2 : (S ≫ ρ) ≫ universalTargetMorphism Y n β ≅
      S ≫ (ρ ≫ universalTargetMorphism Y n β) :=
    Pseudofunctor.StrongTrans.associator S ρ (universalTargetMorphism Y n β)
  have i3 : S ≫ (ρ ≫ universalTargetMorphism Y n β) ≅
      S ≫ universalTargetMorphism Y (n + 1) β := by
    let hom : S ≫ (ρ ≫ universalTargetMorphism Y n β) ⟶
        S ≫ universalTargetMorphism Y (n + 1) β :=
      Pseudofunctor.StrongTrans.whiskerLeft S hEval.hom
    let inv : S ≫ universalTargetMorphism Y (n + 1) β ⟶
        S ≫ (ρ ≫ universalTargetMorphism Y n β) :=
      Pseudofunctor.StrongTrans.whiskerLeft S hEval.inv
    refine ⟨hom, inv, ?_, ?_⟩
    · ext a x
      have hcomp : hEval.hom.as.app a ≫ hEval.inv.as.app a =
          𝟙 ((ρ ≫ universalTargetMorphism Y n β).app a) := by
        have h := congrArg
          (fun m : Pseudofunctor.StrongTrans.Hom
            (ρ ≫ universalTargetMorphism Y n β)
            (ρ ≫ universalTargetMorphism Y n β) => m.as.app a)
          hEval.hom_inv_id
        have h2 : (hEval.hom ≫ hEval.inv).as.app a =
            hEval.hom.as.app a ≫ hEval.inv.as.app a :=
          Pseudofunctor.StrongTrans.homCategory_comp_as_app hEval.hom hEval.inv a
        rw [h2] at h
        simpa only [Pseudofunctor.StrongTrans.homCategory_id_as_app] using h
      have hx := congrArg
        (fun φ : ((ρ ≫ universalTargetMorphism Y n β).app a) ⟶
            ((ρ ≫ universalTargetMorphism Y n β).app a) =>
          φ.toNatTrans.app ((S.app a).toFunctor.obj x)) hcomp
      have hr : (hEval.hom.as.app a).toNatTrans.app
            ((S.app a).toFunctor.obj x) ≫
          (hEval.inv.as.app a).toNatTrans.app ((S.app a).toFunctor.obj x) =
          𝟙 (((ρ ≫ universalTargetMorphism Y n β).app a).toFunctor.obj
            ((S.app a).toFunctor.obj x)) := by
        simpa [Cat.Hom₂.comp_app, Cat.Hom₂.id_app] using hx
      simpa only [hom, inv, Pseudofunctor.StrongTrans.homCategory_comp_as_app,
        Pseudofunctor.StrongTrans.Modification.vcomp,
        Pseudofunctor.StrongTrans.whiskerLeft, Cat.whiskerLeft_app,
        Cat.Hom₂.comp_app, Cat.Hom₂.id_app,
        Pseudofunctor.StrongTrans.homCategory_id_as_app,
        Pseudofunctor.StrongTrans.comp_app, Cat.Hom.comp_toFunctor,
        Functor.comp_obj] using hr
    · ext a x
      have hcomp : hEval.inv.as.app a ≫ hEval.hom.as.app a =
          𝟙 ((universalTargetMorphism Y (n + 1) β).app a) := by
        have h := congrArg
          (fun m : Pseudofunctor.StrongTrans.Hom
            (universalTargetMorphism Y (n + 1) β)
            (universalTargetMorphism Y (n + 1) β) => m.as.app a)
          hEval.inv_hom_id
        have h2 : (hEval.inv ≫ hEval.hom).as.app a =
            hEval.inv.as.app a ≫ hEval.hom.as.app a :=
          Pseudofunctor.StrongTrans.homCategory_comp_as_app hEval.inv hEval.hom a
        rw [h2] at h
        simpa only [Pseudofunctor.StrongTrans.homCategory_id_as_app] using h
      have hx := congrArg
        (fun φ : ((universalTargetMorphism Y (n + 1) β).app a) ⟶
            ((universalTargetMorphism Y (n + 1) β).app a) =>
          φ.toNatTrans.app ((S.app a).toFunctor.obj x)) hcomp
      have hr : (hEval.inv.as.app a).toNatTrans.app
            ((S.app a).toFunctor.obj x) ≫
          (hEval.hom.as.app a).toNatTrans.app ((S.app a).toFunctor.obj x) =
          𝟙 (((universalTargetMorphism Y (n + 1) β).app a).toFunctor.obj
            ((S.app a).toFunctor.obj x)) := by
        simpa [Cat.Hom₂.comp_app, Cat.Hom₂.id_app] using hx
      simpa only [hom, inv, Pseudofunctor.StrongTrans.homCategory_comp_as_app,
        Pseudofunctor.StrongTrans.Modification.vcomp,
        Pseudofunctor.StrongTrans.whiskerLeft, Cat.whiskerLeft_app,
        Cat.Hom₂.comp_app, Cat.Hom₂.id_app,
        Pseudofunctor.StrongTrans.homCategory_id_as_app,
        Pseudofunctor.StrongTrans.comp_app, Cat.Hom.comp_toFunctor,
        Functor.comp_obj] using hr
  exact ⟨i1 ≪≫ i2 ≪≫ i3⟩

end HodgeAtoms.Stack
