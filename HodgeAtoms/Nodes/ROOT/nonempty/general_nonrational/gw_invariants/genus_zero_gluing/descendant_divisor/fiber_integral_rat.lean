module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_string.pairing.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.unfold.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_divisor.scheme_power_dup
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_stable_range.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power_projective_integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.mixedKroneckerPairing_apply.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.chern_pairing_to_chow_degree.coeff_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.reduced_structure_constants.bulk_correlator_coefficient_divisor.coefficient_change_compat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_fs_inputs_exist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_structure.pairing_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology.api
import HodgeAtoms.Nodes.Concepts.stable_map_chow_evaluation.degree_zero
import HodgeAtoms.Nodes.def.chow.chow_proper_flat_positive_push

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology Opposite
open AlgebraicTopology.Singular
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped DirectSum

namespace HodgeAtoms

/-- Compatibility of the divisor degree with extension of coefficients. -/
theorem singularKronecker_rationalToComplex_homology
    (T : TopCat.{0}) (n : ℕ)
    (x : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n)
    (c : Homology ℤ T n) :
    let cℚ := (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 T n c
    let cℂ := (generalChainCoefficientChange.1 (Int.castRingHom ℂ)).2.2.2.1 T n c
    algebraMap ℚ ℂ ((T.singularKronecker (R := ModuleCat.of ℚ ℚ)
        (M := ModuleCat.of ℚ ℚ) ℚ n x).hom cℚ) =
      (T.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) ℂ n
        (rationalToComplexCohomology T n x)).hom cℂ := by
  dsimp only
  rw [← ChernPairing.changeQC_mixedKronecker T n x _,
    mixedKroneckerPairing_apply ℂ T n (rationalToComplexCohomology T n x),
    rationalToKHomology_comp_general T n c]

namespace Stack

/-- On constant maps joint evaluation factors through stabilization. -/
theorem degreeZero_evaluationProduct_factors_through_forgetting
    (Y : SmoothProjectiveComplexVariety) (n : ℕ) (hn : 3 ≤ n) :
    let q := (actualStabilizationStableRange Y n 0 (Or.inr hn)).2.val.2.1
    let P' : StackOver (Spec (.of ℂ)) :=
      ⟨schemeStack (schemePower Y.over (n + 1)).left,
        schemeStackMap (schemePower Y.over (n + 1)).hom⟩
    let M := stableMapDMRealization Y n 0
    let M' := stableMapDMRealization Y (n + 1) 0
    let ev' : StackOver.Hom M' P' := evaluationProductMorphism Y (n + 1) 0
    ∃ f : StackOver.Hom M P', ev' = (show M'.toOver ⟶ P'.toOver from q ≫ f) := by
  intro q P' M M' ev'
  let i : Fin n := ⟨0, by omega⟩
  let p := schemePowerDup Y.over n i
  let P : StackOver (Spec (.of ℂ)) :=
    ⟨schemeStack (schemePower Y.over n).left, schemeStackMap (schemePower Y.over n).hom⟩
  let ev : StackOver.Hom M P := evaluationProductMorphism Y n 0
  let dup : StackOver.Hom P P' := Over.homMk (schemeStackMap p.left) (by
    change (schemeStackMap p.left).vcomp (schemeStackMap (schemePower Y.over (n + 1)).hom) =
      schemeStackMap (schemePower Y.over n).hom
    rw [← schemeStackMap_comp_eq, Over.w p])
  let f : M.toOver ⟶ P'.toOver := ev ≫ dup
  refine ⟨f, ?_⟩
  apply Over.OverMorphism.ext
  apply strongTrans_eq_of_pt
  intro R x
  letI := degreeStableMapProperty_isClosed Y (n + 1) 0
  letI := degreeStableMapProperty_isClosed Y n 0
  let F := (degreeStableMapProperty Y (n + 1) 0).fullsubcategory
  change (totalProj F).Fiber R at x
  rcases x with ⟨⟨T, η⟩, hT⟩
  change T.left = R at hT
  subst R
  rcases T with ⟨L, ⟨⟨⟩⟩, s⟩
  let η' := (((actualStabilizationStableRange Y n 0 (Or.inr hn)).2.val.1).app
    ⟨op (Over.mk s)⟩).toFunctor.obj η
  have qIso := (firstMarkingStabilization_sliceAppIso Y n 0 (Or.inr hn) L s).some.app η
  have hEv := hom_eq (yoneda.obj (schemePower Y.over (n + 1)).left)
    ((f.left.app ⟨op L⟩).toFunctor.map qIso.hom)
  let t := fun j => degreeEvaluationOver Y n 0 (Over.mk s) j η'
  have ht : (fun m => degreeEvaluationOver Y (n + 1) 0 (Over.mk s) m η) =
      Fin.cons (t i) t := by
    funext m
    refine Fin.cases ?_ ?_ m
    · exact (degreeEvaluationOver_eq_of_class_zero Y (n + 1) (Over.mk s) 0 i.succ η).trans
        (firstMarkingStabilization_evaluationOver Y n 0 (Or.inr hn) (Over.mk s) η i)
    · intro j
      exact firstMarkingStabilization_evaluationOver Y n 0 (Or.inr hn) (Over.mk s) η j
  have hLift : (schemePowerLift Y.over (n + 1)
        (fun m => degreeEvaluationOver Y (n + 1) 0 (Over.mk s) m η)).left =
      (schemePowerLift Y.over n t).left ≫ p.left := by
    rw [ht]
    exact congrArg CommaMorphism.left (schemePowerLift_comp_dup Y.over n i t).symm
  exact (evaluationProductMorphism_onFamily Y (n + 1) 0 L s η).trans
    (hLift.trans ((congrArg (· ≫ p.left)
      (evaluationProductMorphism_onFamily Y n 0 L s η')).symm.trans hEv.symm))

end Stack

/-- Complexification of the rational descendant pairing. -/
theorem descendantPairing_complexify
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over)) (d : ℕ)
    (α : Fin n → OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ)
    (z : Stack.rationalChowGroup (Stack.stableMapDMRealization Y n β).X (d : ℤ)) :
    (descendantPairing Y n β d α z : ℂ) =
      mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint (schemePower Y.over n))) (2 * d)
        ((externalCupProduct ℂ n (Stack.schemePowerProjTop Y.over n)
          (DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over))) ∘ α))
            (2 * d)) (Stack.evaluationCycleClass Y n β d z) := by
  rw [descendantPairing_eq, externalCupProduct_rationalToComplex, DirectSum.map_apply,
    liebermanRationalStructurePairingCompatibility]

/-- The tail projections on a power are the projections after dropping the head. -/
theorem schemePowerProjTop_tail (Y : SmoothProjectiveComplexVariety) (n : ℕ) :
    let TY := TopCat.of (ComplexPoint Y.over)
    let TP : TopCat.{0} := TopCat.of (ComplexPoint (schemePower Y.over n))
    let TP' : TopCat.{0} := TopCat.of (ComplexPoint (schemePower Y.over (n + 1)))
    let drop : TP' ⟶ TP := complexAnalytification.map (schemePowerDropFirst Y.over n)
    let f : Fin n → (TP ⟶ TY) := Stack.schemePowerProjTop Y.over n
    let f' : Fin (n + 1) → (TP' ⟶ TY) := Stack.schemePowerProjTop Y.over (n + 1)
    (fun i : Fin n => f' i.succ) = fun i => drop ≫ f i := by
  intro TY TP TP' drop f f'
  funext i
  dsimp only [f', drop, f, Stack.schemePowerProjTop]
  have hp : schemePowerDropFirst Y.over n ≫
      Over.homMk (Limits.WidePullback.π (fun _ : Fin n => Y.over.hom) i)
        (Limits.WidePullback.π_arrow (fun _ : Fin n => Y.over.hom) i) =
      Over.homMk (Limits.WidePullback.π (fun _ : Fin (n + 1) => Y.over.hom) i.succ)
        (Limits.WidePullback.π_arrow (fun _ : Fin (n + 1) => Y.over.hom) i.succ) := by
    apply Over.OverMorphism.ext
    exact Limits.WidePullback.lift_π (fun _ : Fin n => Y.over.hom) _ _ _ i
  exact (congrArg complexAnalytification.map hp.symm).trans
    (complexAnalytification.map_comp _ _)

/-- Flat pullback contributes the divisor degree times the old pairing. -/
theorem descendantPairing_flatPullback_divisor
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n) :
    let TY : TopCat.{0} := TopCat.of (ComplexPoint Y.over)
    let H : ℕ → Type := fun r =>
      ↥(TY.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)
    let βℚ := (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 TY 2
      (IntegralKronecker.homologyComparison TY 2 β)
    let M := Stack.stableMapDMRealization Y n β
    let M' := Stack.stableMapDMRealization Y (n + 1) β
    let q := (Stack.actualStabilizationStableRange Y n β hStable).2.val.2.1
    ∀ (hM : Stack.IsSeparatedDMFiniteType M) (hM' : Stack.IsSeparatedDMFiniteType M')
      (flat : Stack.IsFlatMorphismDMStacks q.left)
      (pure : Stack.IsPureRelativeDimensionDMStacks q.left 1)
      (d : ℕ) (z : Stack.rationalChowGroup M.X (d : ℤ))
      (D : H 2) (α : Fin n → ⨁ r : ℕ, H r),
      descendantPairing Y (n + 1) β (d + 1) (Fin.cons (DirectSum.of H 2 D) α)
          (Stack.rationalChowFlatPullback hM' hM q flat 1 pure (d : ℤ) z) =
        (TY.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ 2 D).hom βℚ *
          descendantPairing Y n β d α z := by
  by_cases hβ : β = 0
  · subst β
    intro TY H βℚ M M' q hM hM' flat pure d z D α
    have hn : 3 ≤ n := hStable.resolve_left (fun h => h rfl)
    have hb : βℚ = 0 := by
      dsimp only [βℚ]
      rw [map_zero, map_zero]
    rw [hb, map_zero, zero_mul, descendantPairing_eq]
    let Yn := schemePower Y.over (n + 1)
    let P : Stack.StackOver (Spec (.of ℂ)) :=
      ⟨Stack.schemeStack Yn.left, schemeStackMap Yn.hom⟩
    let ev : Stack.StackOver.Hom M' P := evaluationProductMorphism Y (n + 1) 0
    have pr := schemePower_projective_integral Y (n + 1)
    letI : IsProjective Yn.hom := pr.2.2.1
    letI : LocallyOfFiniteType Yn.hom := pr.2.2.2.1
    letI : IsSeparated Yn.hom := pr.2.2.2.2.1
    letI : QuasiCompact Yn.hom := pr.2.2.2.2.2
    have hP : Stack.IsSeparatedDMFiniteType P := Stack.schemeStackOver_dm_ft Yn
    obtain ⟨f, hf⟩ := Stack.degreeZero_evaluationProduct_factors_through_forgetting Y n hn
    have pf := Stack.properDMStack_hom_isProper hM hP
      (Stack.stableMapDMRealization_properties.{0} Y n 0).2.2.2.2.2 f
    obtain ⟨pq, kill⟩ := Stack.chowProperPushforward_flatPullback_positive hM' hM q
      (Stack.actualStabilizationStableRange_morphism_properties Y n 0 (Or.inr hn)).1
      flat 1 Nat.one_pos pure
    let a := Stack.rationalChowFlatPullback hM' hM q flat 1 pure (d : ℤ) z
    have hz : ∀ he : Stack.IsProperMorphismDMStacks hM' hP ev,
        Stack.chowProperPushforward ℂ ((d + 1 : ℕ) : ℤ) hM' hP ev he a = 0 := by
      refine Eq.mp (congrArg (fun r => ∀ he : Stack.IsProperMorphismDMStacks hM' hP r,
        Stack.chowProperPushforward ℂ ((d + 1 : ℕ) : ℤ) hM' hP r he a = 0) hf.symm) ?_
      intro he
      exact (LinearMap.congr_fun
        (Stack.chowProperPushforward_comp ℂ ((d + 1 : ℕ) : ℤ) hM' hM hP q f pq pf).2 a).trans
          ((congrArg (Stack.chowProperPushforward ℂ ((d + 1 : ℕ) : ℤ) hM hP f pf)
            (kill (d : ℤ) z)).trans (map_zero _))
    unfold Stack.evaluationCycleClass
    dsimp only
    rw [hz, map_zero, map_zero, map_zero]
  · intro TY H βℚ M M' q hM hM' flat pure d z D α
    let HC : ℕ → Type := fun r =>
      ↥(TY.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)
    let DC := rationalToComplexCohomology TY 2 D
    let γ := DirectSum.map (rationalToComplexCohomology TY) ∘ α
    have hc : DirectSum.map (rationalToComplexCohomology TY) ∘
        Fin.cons (DirectSum.of H 2 D) α = Fin.cons (DirectSum.lof ℂ ℕ HC 2 DC) γ := by
      funext m
      refine Fin.cases ?_ ?_ m
      · simp only [Function.comp_apply, Fin.cons_zero, DirectSum.map_of, DirectSum.lof_eq_of, DC]
        exact DirectSum.map_of (rationalToComplexCohomology TY) 2 D
      · intro i
        simp only [Function.comp_apply, Fin.cons_succ, γ]
    have hdeg := singularKronecker_rationalToComplex_homology TY 2 D
      (IntegralKronecker.homologyComparison TY 2 β)
    dsimp only at hdeg
    rw [eq_ratCast] at hdeg
    apply Rat.cast_injective (α := ℂ)
    rw [Rat.cast_mul, descendantPairing_complexify, descendantPairing_complexify, hc, hdeg]
    let TP : TopCat.{0} := TopCat.of (ComplexPoint (schemePower Y.over n))
    let TP' : TopCat.{0} := TopCat.of (ComplexPoint (schemePower Y.over (n + 1)))
    let drop : TP' ⟶ TP := complexAnalytification.map (schemePowerDropFirst Y.over n)
    let f : Fin n → (TP ⟶ TY) := Stack.schemePowerProjTop Y.over n
    let f' : Fin (n + 1) → (TP' ⟶ TY) := Stack.schemePowerProjTop Y.over (n + 1)
    let Γ := externalCupProduct ℂ n f γ
    let u := ordinaryCohomologyPullback ℂ (f' 0).hom (DirectSum.lof ℂ ℕ HC 2 DC)
    rw [externalCupProduct_cons ℂ drop n f f' (schemePowerProjTop_tail Y n)]
    have hu : u = DirectSum.of _ 2 (TopCat.singularCohomologyMap (f' 0) 2 DC) :=
      (Stack.ordinaryCohomologyPullback_lof ℂ (f' 0) 2 DC).trans (DirectSum.lof_eq_of _ _ _ _ _)
    have hComp : (u * ordinaryCohomologyPullback ℂ drop.hom Γ) (2 * (d + 1)) =
        (u * ordinaryCohomologyPullback ℂ drop.hom
          (DirectSum.lof ℂ ℕ _ (2 * d) (Γ (2 * d)))) (2 * (d + 1)) := by
      rw [Stack.ordinaryCohomologyPullback_lof, DirectSum.lof_eq_of, hu]
      rw [Stack.directSum_of_mul_apply_of_eq 2 (2 * d) (2 * (d + 1)) (by ring)]
      rw [Stack.ordinaryCohomologyPullback_apply]
    rw [hComp]
    have key := Stack.firstMarkingCycleFiberIntegral Y n β hβ hM hM' flat pure d z DC (Γ (2 * d))
    rw [integralToComplexHomology_eq] at key
    exact key

end HodgeAtoms
