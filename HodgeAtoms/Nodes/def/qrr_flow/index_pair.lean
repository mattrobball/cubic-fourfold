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

/-- Pair a total Chow operation in codimension j after capping the virtual class
with the descendants and pushing its image to the evaluation product. -/
def qrrFlowIndexPairing (F : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint F.over))
    (b : Fin n → ℕ) (a : Fin n → OrdinaryCohomologyRing (ComplexPoint F.over) ℂ) (j : ℕ) :
    Module.End ℚ (DirectSum ℤ fun m => rationalChowGroup (stableMapDMRealization F n β).X m) →ₗ[ℚ] ℂ := by
  let D : ℤ := Stack.gwVirtualDimension F n β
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
  -- `ψ_1^{b_1} ∩ ⋯ ∩ ψ_n^{b_n} ∩ [M]^vir`, of degree `D - |b|`.
  let descendant : rationalChowGroup M.X (D - ∑ i, (b i : ℤ)) :=
    DirectSum.component ℚ ℤ (fun d => rationalChowGroup M.X d) (D - ∑ i, (b i : ℤ))
      (((List.finRange n).map fun i => stableMapPsiPowerTotal F n β i (b i)).prod
        (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup M.X d) D (virtualFundamentalClass F n β D)))
  let degree : ℤ := D - ∑ i, (b i : ℤ) - (j : ℤ)
  letI : AlgebraicGeometry.IsIntegral Fn.left := hFnProps.1
  letI : IsProjective Fn.hom := hFnProps.2.2.1
  let x := DirectSum.lof ℚ ℤ (fun d => rationalChowGroup M.X d) (D - ∑ i, (b i : ℤ)) descendant
  let c := DirectSum.component ℚ ℤ (fun d => rationalChowGroup M.X d) degree
  let evPush := chowProperPushforward ℂ degree hM hFn ev hEvProper
  let evCycle := LinearMap.lTensor ℚ (chowGroupSchemeStackHom ℂ Fn.left degree).toIntLinearMap
  let pair := totalMixedKroneckerPairing ℂ (TopCat.of (ComplexPoint Fn))
    (externalCupProduct ℂ n (schemePowerProjTop F.over n) a)
  exact
    { toFun := fun A => pair (projectiveCycleClassTotal Fn degree (evCycle (evPush (c (A x)))))
      map_add' := by intros; simp only [LinearMap.add_apply, map_add]
      map_smul' := by intros; simp only [LinearMap.smul_apply, map_rat_smul, RingHom.id_apply] }

end HodgeAtoms
