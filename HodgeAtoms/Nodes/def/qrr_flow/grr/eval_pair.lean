module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.qrr_flow
public import HodgeAtoms.Nodes.«def».qrr_flow.api
import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme_hom
import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_psi_power_total
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism

public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack

/-- Test a total stable-map cycle in a specified dimension by joint evaluation. -/
def qrrFlowEvaluationPairing (F : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint F.over))
    (a : Fin n → OrdinaryCohomologyRing (ComplexPoint F.over) ℂ) (degree : ℤ) :
    (DirectSum ℤ fun m => rationalChowGroup (stableMapDMRealization F n β).X m) →ₗ[ℚ] ℂ := by
  let M := stableMapDMRealization F n β
  let Fn := schemePower F.over n
  have hFnProps := schemePower_projective_integral F n
  letI : IsLocallyNoetherian Fn.left := hFnProps.2.1
  letI : IsSeparated Fn.hom := hFnProps.2.2.2.2.1
  letI : LocallyOfFiniteType Fn.hom := hFnProps.2.2.2.1
  letI : QuasiCompact Fn.hom := hFnProps.2.2.2.2.2
  letI : Fn.left.Over (Spec (.of ℂ)) := ⟨Fn.hom⟩
  letI : LocallyOfFiniteType (Fn.left ↘ Spec (.of ℂ)) := hFnProps.2.2.2.1
  let FnStack : StackOver (Spec (.of ℂ)) := ⟨schemeStack Fn.left, schemeStackMap Fn.hom⟩
  have hM := stableMapDMRealization_dm F n β
  have hMprop := (stableMapDMRealization_properties.{0} F n β).2.2.2.2.2
  have hFn : IsDeligneMumford FnStack.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack FnStack ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack FnStack := schemeStackOver_dm_ft Fn
  let ev : StackOver.Hom M FnStack := evaluationProductMorphism F n β
  have hEvProper : IsProperMorphismDMStacks hM hFn ev :=
    properDMStack_hom_isProper hM hFn hMprop ev
  letI : AlgebraicGeometry.IsIntegral Fn.left := hFnProps.1
  letI : IsProjective Fn.hom := hFnProps.2.2.1
  let c := DirectSum.component ℚ ℤ (fun d => rationalChowGroup M.X d) degree
  let evPush := chowProperPushforward ℂ degree hM hFn ev hEvProper
  let evCycle := LinearMap.lTensor ℚ (chowGroupSchemeStackHom ℂ Fn.left degree).toIntLinearMap
  let pair := totalMixedKroneckerPairing ℂ (TopCat.of (ComplexPoint Fn))
    (externalCupProduct ℂ n (schemePowerProjTop F.over n) a)
  exact
    { toFun := fun x => pair (projectiveCycleClassTotal Fn degree (evCycle (evPush (c x))))
      map_add' := by intros; simp only [map_add]
      map_smul' := by intros; simp only [map_rat_smul, RingHom.id_apply] }

end HodgeAtoms
