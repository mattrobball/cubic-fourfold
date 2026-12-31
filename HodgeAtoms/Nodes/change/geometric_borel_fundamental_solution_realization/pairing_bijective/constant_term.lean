module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.«def».iritani.borel_gysin_global
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.ordinary_loop_pairing
import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage.three_point_component.api
import HodgeAtoms.Nodes.«def».iritani.borel_gysin_global.api
import HodgeAtoms.Nodes.«def».iritani.borel_stage_res_stage_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.ordinary_loop_pairing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.tau_ceti_poincare_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.tau_ceti_poincare_pairing.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers.stage_unit
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stage_algebra
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.lambda_power
import HodgeAtoms.Nodes.change.virtual_borel_pushforward.change_of_space
import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_fibre_integration.pairing_component.api
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.self_map.integral_coefficients.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability
import HodgeAtoms.Nodes.«def».iritani.borel_stage_gysin.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.stage_surj
import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage.three_point_cycle.stage_zero
import HodgeAtoms.Nodes.change.virtual_borel_pushforward.point_stage

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open AlgebraicTopology.Singular HodgeAtoms.Stack
open scoped MonObj

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- Restriction to the fibre factors through the stage of dimension zero. -/
private theorem borelFibreInclusion_pullback_stage_zero (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z]
    [ContinuousSMul ℂˣ Z] (x : BorelCohomologyRing Z ℂ) :
    ordinaryCohomologyPullback ℂ (borelFibreInclusion Z 0).hom (borelStageRestriction Z 0 x) =
      borelGlobalRes Z x := by
  induction x using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | of k a =>
    rw [borelGlobalRes_of, ← borelStageRes_stageComponent Z 0 k a, ← DirectSum.lof_eq_of ℂ,
      borelStageRestriction_of]
    refine (Stack.ordinaryCohomologyPullback_lof ℂ (borelFibreInclusion Z 0) k _).trans ?_
    rw [DirectSum.lof_eq_of]
    exact congrArg (DirectSum.of (fun r : ℕ =>
      ((TopCat.of Z).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r : Type)) k)
      (borelStageRes_apply Z 0 k _).symm

/-- The constant term of the degree-zero three-point value with the unit is the ordinary Poincaré
pairing of the restrictions to the fibre. -/
@[blueprint "geometric_borel_pairing_constant_term"]
theorem geometricBorelPairing_constantTerm (Y : SmoothProjectiveComplexVariety)
    [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (x y : BorelCohomologyRing (ComplexPoint Y.over) ℂ) (p : Polynomial ℂ)
    (h : IsGeometricBorelDescendantValue Y 3 0 ![x, y, 1] (fun _ => 0) p) :
    p.coeff 0 = ordinaryPoincarePairing Y (borelGlobalRes (ComplexPoint Y.over) x)
      (borelGlobalRes (ComplexPoint Y.over) y) := by
  obtain ⟨⟨stages, mark, compat, hv⟩, -⟩ := h
  obtain ⟨st, hst, he⟩ := geometricBorelDescendantIntegral_threePoint_component Y ![x, y, 1]
    stages mark compat 0 0 le_rfl
  let _ := st.hausdorff
  let _ := st.charts
  let _ := st.compact
  let t := TopologicalSpace.dim Y.over.left + 0
  letI hYs : SmoothOfRelativeDimension t Y.over.hom :=
    (inferInstance : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
  obtain ⟨δ, hz, hp, hpr⟩ := hst.threePoint_cycle_zero hst.threePoint_dimension.symm
  let π := borelApproximationMap (ContinuousMap.const (ComplexPoint Y.over) PUnit.unit)
    (fun _ _ => rfl) 0
  let v : Fin 3 → OrdinaryCohomologyRing (borelApproximation (ComplexPoint Y.over) 0) ℂ :=
    fun i => borelStageRestriction (ComplexPoint Y.over) 0 (![x, y, 1] i)
  have hu : v 2 = 1 := by
    change borelStageRestriction (ComplexPoint Y.over) 0 1 = 1
    rw [← atStageMap_eq_borelStageRestriction, ← atStage_eq_atStageMap]
    exact borelStageRestriction_one _ 0
  let τ : ℂ := ordinaryPoincarePairing Y (borelGlobalRes (ComplexPoint Y.over) x)
    (borelGlobalRes (ComplexPoint Y.over) y)
  have hint : (HomologicalComplex.homologyMap
        ((betti_hc_cochain_comparison ℂ).choose (borelApproximation PUnit.{1} 0)).inv 0).hom
      (virtualBorelPushforward ℂ (2 * 0) (2 * t) st.orientation st.p
        (qToCHomology _ (2 * t) (homologyMap ℚ (2 * t) δ (rationalFundamentalClass t Y.over)))
        (externalCupProduct ℂ 3 st.pr v) 0) =
      τ • (1 : OrdinaryCohomologyRing (borelApproximation PUnit.{1} 0) ℂ) 0 := by
    rw [virtualBorelPushforward_threePoint_diagonal (2 * 0) (2 * t) st.orientation st.p
      st.pr π δ (borelFibreInclusion (ComplexPoint Y.over) 0) hp hpr
      (rationalFundamentalClass t Y.over) v hu]
    refine (congrArg (fun w : DirectSum ℕ
        (fun j => ↥(Cohomology ℂ (TopCat.of (borelApproximation PUnit.{1} 0)) j)) =>
      (HomologicalComplex.homologyMap
        ((betti_hc_cochain_comparison ℂ).choose (borelApproximation PUnit.{1} 0)).inv 0).hom (w 0))
      ((virtualBorelPushforward_homologyMap (2 * 0) (2 * t) st.orientation
        (borelFibreInclusion (ComplexPoint Y.over) 0) π _ (v 0 * v 1)).trans
        (congrArg (virtualBorelPushforward ℂ (2 * 0) (2 * t) st.orientation
          (borelFibreInclusion (ComplexPoint Y.over) 0 ≫ π) _) (map_mul _ (v 0) (v 1))))).trans ?_
    have h0 := borelFibreInclusion_pullback_stage_zero (ComplexPoint Y.over) x
    have h1 := borelFibreInclusion_pullback_stage_zero (ComplexPoint Y.over) y
    refine (congrArg (fun w => (HomologicalComplex.homologyMap
        ((betti_hc_cochain_comparison ℂ).choose (borelApproximation PUnit.{1} 0)).inv 0).hom
      (virtualBorelPushforward ℂ (2 * 0) (2 * t) st.orientation
        (borelFibreInclusion (ComplexPoint Y.over) 0 ≫ π)
        (qToCHomology _ (2 * t) (rationalFundamentalClass t Y.over)) w 0))
      (congrArg₂ (· * ·) h0 h1)).trans ?_
    refine (virtualBorelPushforward_point_stage Y.over t st.orientation hst.complexOrientation _
      _).trans ?_
    congr 1
    refine Eq.trans ?_ (ordinaryPoincarePairing_eq_tauCeti Y _ _).symm
    rw [tauCetiPoincarePairing_apply, mul_one]
    exact (tauCetiPoincarePairing_apply t Y.over _ _).symm
  have hstab : ∀ a, borelStabilityEquiv (ModuleCat.of ℂ ℂ) PUnit.{1} 0 0 le_rfl a = a := by
    intro a
    rw [borelStabilityEquiv_apply, finiteModelInclusion_self]
    exact singularCohomologyMap_id_apply 0 a
  have h0 : (Polynomial.aeval (borelLambda PUnit.{1} ℂ) p) 0 = τ • (1 : BorelCohomologyRing PUnit.{1} ℂ) 0 := by
    refine (congrArg (fun w : BorelCohomologyRing PUnit.{1} ℂ => w 0) hv).trans (he.trans ?_)
    refine (hstab _).trans ?_
    refine (congrArg (fun z => (HomologicalComplex.homologyMap
        ((betti_hc_cochain_comparison ℂ).choose (borelApproximation PUnit.{1} 0)).inv 0).hom
      (virtualBorelPushforward ℂ (2 * 0) (2 * t) st.orientation st.p
        (qToCHomology _ (2 * t) z) (externalCupProduct ℂ 3 st.pr v) 0)) hz).trans ?_
    refine hint.trans (congrArg (τ • ·) ?_)
    have hone : borelStageRestriction PUnit.{1} 0 1 = 1 := by
      rw [← atStageMap_eq_borelStageRestriction, ← atStage_eq_atStageMap]
      exact borelStageRestriction_one _ 0
    exact (congrArg (fun w : OrdinaryCohomologyRing (borelApproximation PUnit.{1} 0) ℂ => w 0)
      hone).symm.trans (borelStageRestriction_self_component (Y := PUnit.{1}) 0 1)
  by_contra hne
  refine aeval_borelLambda_punit_component_ne_zero (p - Polynomial.C τ) 0 ?_ ?_
  · rw [Polynomial.coeff_sub, Polynomial.coeff_C_zero]
    exact sub_ne_zero.mpr hne
  · rw [map_sub, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    refine (DirectSum.sub_apply _ _ _).trans ?_
    rw [DirectSum.smul_apply]
    exact sub_eq_zero.mpr h0

end HodgeAtoms
