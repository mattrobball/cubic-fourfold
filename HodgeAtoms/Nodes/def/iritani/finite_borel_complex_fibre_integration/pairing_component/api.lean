module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«f9c2b36de02e2b3dd7b0ea71».master_borel_pushforward_lambda.stage_push
import all HodgeAtoms.Nodes.change.«f9c2b36de02e2b3dd7b0ea71».master_borel_pushforward_lambda.stage_push
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
public import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_fibre_integration.virtual_borel_comparison
import HodgeAtoms.Nodes.Concepts.borel_stage_complex_orientation.api

public noncomputable section

open CategoryTheory AlgebraicTopology.Singular TauCeti
open scoped Manifold ContDiff

namespace HodgeAtoms

variable {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]

theorem borelStageRestriction_self_component (s : ℕ) (x : BorelCohomologyRing Y ℂ) :
    borelStageRestriction Y s x s = x s := by
  induction x using DirectSum.induction_on with
  | zero => simp; rfl
  | add x y hx hy => rw [map_add, DirectSum.add_apply, hx, hy, DirectSum.add_apply]; rfl
  | of k a =>
    change borelStageRestriction Y s (DirectSum.lof ℂ ℕ (borelRingFamily Y) k a) s = _
    rw [borelStageRestriction_of, DirectSum.lof_eq_of]
    by_cases h : s = k
    · subst k
      rw [DirectSum.of_eq_same, DirectSum.of_eq_same, borelStageComponent_of_le le_rfl,
        finiteModelInclusion_self, TopCat.singularCohomologyMap_id]
      rfl
    · rw [DirectSum.of_eq_of_ne _ _ _ h, DirectSum.of_eq_of_ne _ _ _ h]; rfl

variable (m : ℕ) [ChartedSpace (Fin m → ℂ) Y] [IsManifold 𝓘(ℂ, Fin m → ℂ) ω Y]
  (hY : BorelStageComplexManifolds Y m)

theorem borelPushforwardToPoint_component (q : ℕ) (x : BorelCohomologyRing Y ℂ) :
    EquivariantLoop.borelPushforwardToPoint m hY x q =
      borelStabilityEquiv (ModuleCat.of ℂ ℂ) PUnit.{1} q (q + 2 * m) (by omega)
        (stagePush m hY (q + 2 * m) (q + 2 * m) q (by omega) (x (q + 2 * m))) := by
  let L : borelRingFamily Y (q + 2 * m) →ₗ[ℂ] borelRingFamily PUnit.{1} q :=
    (borelStabilityEquiv (ModuleCat.of ℂ ℂ) PUnit.{1} q (q + 2 * m) (by omega)).toLinearMap.comp
      (stagePush m hY (q + 2 * m) (q + 2 * m) q (by omega))
  change EquivariantLoop.borelPushforwardToPoint m hY x q = L (x (q + 2 * m))
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, DirectSum.add_apply, hx, hy, DirectSum.add_apply, map_add]
  | of k a =>
    by_cases hk : k = q + 2 * m
    · subst k
      rw [DirectSum.of_eq_same (β := borelRingFamily Y), borelPushforwardToPoint_of m hY _ q rfl]
      refine (DirectSum.of_eq_same (β := borelRingFamily PUnit.{1}) q _).trans ?_
      exact (borelStabilityEquiv_apply ℂ (ModuleCat.of ℂ ℂ) PUnit.{1} q (q + 2 * m)
        (by omega) (stagePush m hY (q + 2 * m) (q + 2 * m) q (by omega) a)).symm
    · rw [DirectSum.of_eq_of_ne (β := borelRingFamily Y) k _ a (Ne.symm hk), map_zero]
      by_cases h : k < 2 * m
      · rw [borelPushforwardToPoint_of_eq_zero m hY k h]
       ; rfl
      · rw [borelPushforwardToPoint_of m hY k (k - 2 * m) (by omega)]
        exact DirectSum.of_eq_of_ne (β := borelRingFamily PUnit.{1}) _ _ _ (by omega)

theorem borelPushforwardToPoint_component_virtual (q : ℕ) (x : BorelCohomologyRing Y ℂ)
    [T2Space (borelApproximation PUnit.{1} (q + 2 * m))]
    [CompactSpace (borelApproximation PUnit.{1} (q + 2 * m))]
    [ChartedSpace (Fin (2 * (q + 2 * m)) → ℝ) (borelApproximation PUnit.{1} (q + 2 * m))]
    (o : HomologicalOrientation (borelApproximation PUnit.{1} (q + 2 * m))
      (Fin (2 * (q + 2 * m)) → ℝ) (2 * (q + 2 * m)))
    (ho : BorelStageComplexOrientation (q + 2 * m) o) :
    let s := q + 2 * m
    letI := (hY s).choose
    letI := (hY s).choose_spec.choose
    letI := (hY s).choose_spec.choose_spec.choose
    letI := (hY s).choose_spec.choose_spec.choose_spec.1
    letI := complexChartRealCharts (m + s) (borelApproximation Y s)
    let z := coefficientFundamentalClass ℂ (2 * (m + s)) (borelApproximation Y s)
      (complexChartTauOrientationData (m + s) (borelApproximation Y s))
    let p := borelApproximationMap (ContinuousMap.const Y PUnit.unit) (fun _ _ => rfl) s
    EquivariantLoop.borelPushforwardToPoint m hY x q =
      borelStabilityEquiv (ModuleCat.of ℂ ℂ) PUnit.{1} q s (by dsimp [s]; omega)
        ((HomologicalComplex.homologyMap
          ((betti_hc_cochain_comparison ℂ).choose (borelApproximation PUnit.{1} s)).inv q).hom
          ((virtualBorelPushforward ℂ (2 * s) (2 * (m + s)) o p z
            (borelStageRestriction Y s x)) q)) := by
  let s := q + 2 * m
  let := (hY s).choose
  let := (hY s).choose_spec.choose
  let := (hY s).choose_spec.choose_spec.choose
  let := (hY s).choose_spec.choose_spec.choose_spec.1
  let := complexChartRealCharts (m + s) (borelApproximation Y s)
  let := EquivariantLoop.pointChartedSpace
  let hp := EquivariantLoop.pointBorelStageComplexManifolds s
  let := hp.choose_spec.choose_spec.choose
  let := hp.choose_spec.choose_spec.choose_spec.1
  let := complexChartRealCharts (0 + s) (borelApproximation PUnit.{1} s)
  let p := borelApproximationMap (ContinuousMap.const Y PUnit.unit) (fun _ _ => rfl) s
  let z := coefficientFundamentalClass ℂ (2 * (m + s)) (borelApproximation Y s)
    (complexChartTauOrientationData (m + s) (borelApproximation Y s))
  have he := virtualBorelPushforward_borelStageComplexOrientation_eq ℂ s (2 * (m + s))
    _ _ o _ ho (pointBorelStageComplexManifolds_borelStageComplexOrientation s) p z
    (borelStageRestriction Y s x)
  have hc := virtualBorelPushforward_component_eq_bettiOrientedGysinPushforward m q
    (complexChartTauOrientationData (m + s) (borelApproximation Y s))
    (complexChartTauOrientationData (0 + s) (borelApproximation PUnit.{1} s)) p
    (borelStageRestriction Y s x)
  dsimp only
  rw [borelPushforwardToPoint_component, he, hc, borelStageRestriction_self_component]
  rfl

end HodgeAtoms
