module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.zariski_etale_module_finite_locally_free
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_chern_character_total
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_psi_power_total
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_chern_character_total.api
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_chern_character.api
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_chern_character_eq
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_resolution_chern_character.api
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_ofTrans.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.first_chern_chow_operation_iter_iso_congr
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_character_total_commute
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total_commute
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_psi_power_total.api
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total.api
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_polynomial_operation.api
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.api
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.twist_iter

public import HodgeAtoms.Nodes.«def».qrr_flow.grr.eval_pair
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_class
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.index_projection
public import HodgeAtoms.Nodes.«def».qrr_flow.virtual_pair
import HodgeAtoms.Nodes.«def».qrr_flow.grr.transport.api
import HodgeAtoms.Nodes.«def».qrr_flow.grr.cycle
import all HodgeAtoms.Nodes.«def».qrr_flow.grr.eval_pair
import all HodgeAtoms.Nodes.«def».qrr_flow.virtual_pair

public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack SchemeEtaleZariski QRR

local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)
variable (F : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint F.over))

/-- Descendants and the residual twist precede joint evaluation. -/
theorem qrrFlowVirtualPairing_eval (b : Fin n → ℕ) (a : Fin n → CohomologyRing F)
    (j : ℕ) (A : Module.End ℚ CH[stableMapDMRealization F n β])
    (x : CH[stableMapDMRealization F n β]) :
    qrrFlowVirtualPairing F n β b a j A x =
      qrrFlowEvaluationPairing F n β a (gwVirtualDimension F n β - ∑ i, (b i : ℤ) - (j : ℤ))
        (A (((List.finRange n).map fun i => stableMapPsiPowerTotal F n β i (b i)).prod x)) := by
  rfl

/-- A bundle character on the moduli space commutes with each twist coefficient. -/
theorem qrrFlowGRRTwistCharacter {W : Finset ℤ} (hW : 0 ∉ W)
    (B : W → FiniteLocallyFreeSheaf F.scheme) (r j : ℕ) :
    let M := stableMapDMRealization F n β
    let hY := stableMapDMRealization_dm F n β
    ∀ (G : StackFiniteLocallyFreeModule M.X) (g : ℕ)
      (hg : ∀ x t, (G.pullback x).rank t = g) (l : ℕ),
    let T : Module.End ℚ CH[M] := DirectSum.toModule ℚ ℤ _ fun m =>
      (DirectSum.lof ℚ ℤ _ (m - (l : ℤ))).comp ((dmStackChernCharacter M hY).1 G g hg l m)
    ∀ x, T (((qrrFlowTwistingOperationTotal n β W hW B j).coeff r).val x) =
      ((qrrFlowTwistingOperationTotal n β W hW B j).coeff r).val (T x) := by
  intro M hY G g hg l T
  refine qrrFlowGRRTwistTransport n n β hW B T ?_ r j
  intro α k _
  let V := B α
  let V' := (normalChartEtaleModule F.scheme).obj V.obj
  let hV' := zariskiEtaleModule_isFiniteLocallyFree F.scheme V
  let A := fun d : ℤ => rationalChowGroup M.X d
  let Dsum := DirectSum ℤ A
  obtain ⟨U, R, hR⟩ :=
    stableMapIndexChernCharacter_exists_resolution (Y := F) (n := n) (β := β) V' hV'
  let idxOp (E : StackFiniteLocallyFreeModule M.X) (r : ℕ)
      (hE : ∀ (x : M.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (E.pullback x).rank t = r) (k0 : ℕ) : Module.End ℚ Dsum :=
    DirectSum.toModule ℚ ℤ Dsum fun m =>
      (DirectSum.lof ℚ ℤ A (m - (k0 : ℤ))).comp
        ((dmStackChernCharacter M hY).1 E r hE k0 m)
  have hI_eq : stableMapIndexChernCharacterTotal n β V' hV' k =
      idxOp R.EA R.rankA R.rank_A k - idxOp R.EB R.rankB R.rank_B k := by
    apply DirectSum.linearMap_ext
    intro m
    apply LinearMap.ext
    intro γ
    have hL := stableMapIndexChernCharacterTotal_lof (Y := F) (n := n) (β := β) V' hV' k m γ
    have hA : idxOp R.EA R.rankA R.rank_A k (DirectSum.lof ℚ ℤ A m γ) =
        DirectSum.lof ℚ ℤ A (m - (k : ℤ))
          ((dmStackChernCharacter M hY).1 R.EA R.rankA R.rank_A k m γ) :=
      DirectSum.toModule_lof ℚ m γ
    have hB : idxOp R.EB R.rankB R.rank_B k (DirectSum.lof ℚ ℤ A m γ) =
        DirectSum.lof ℚ ℤ A (m - (k : ℤ))
          ((dmStackChernCharacter M hY).1 R.EB R.rankB R.rank_B k m γ) :=
      DirectSum.toModule_lof ℚ m γ
    change stableMapIndexChernCharacterTotal n β V' hV' k (DirectSum.lof ℚ ℤ A m γ) =
      idxOp R.EA R.rankA R.rank_A k (DirectSum.lof ℚ ℤ A m γ) -
        idxOp R.EB R.rankB R.rank_B k (DirectSum.lof ℚ ℤ A m γ)
    rw [hL, hA, hB, ← (DirectSum.lof ℚ ℤ A (m - (k : ℤ))).map_sub]
    congr 1
    rw [hR k m, R.chernCharacter_def]
    exact (LinearMap.sub_apply _ _ γ).symm
  have hcomm (E : StackFiniteLocallyFreeModule M.X) (e : ℕ)
      (he : ∀ x t, (E.pullback x).rank t = e) : Commute T (idxOp E e he k) :=
    dmStackChernCharacter_total_commute M hY G E g e hg he l k T (idxOp E e he k)
      (fun m x => DirectSum.toModule_lof ℚ m x) (fun m x => DirectSum.toModule_lof ℚ m x)
  have h : Commute T (stableMapIndexChernCharacterTotal n β V' hV' k) := by
    rw [hI_eq]
    apply LinearMap.ext
    intro z
    simp only [Module.End.mul_apply, LinearMap.sub_apply, map_sub]
    exact congrArg₂ (· - ·) (LinearMap.congr_fun (hcomm R.EA R.rankA R.rank_A).eq z)
      (LinearMap.congr_fun (hcomm R.EB R.rankB R.rank_B).eq z)
  exact fun x => LinearMap.congr_fun h.eq x

/-- In any integer dimension a character pulled from the chosen evaluation
factor acts on the insertion there. The input cycle can be inhomogeneous. -/
theorem qrrFlowGRREvalCharacter (i : Fin n) (V : FiniteLocallyFreeSheaf F.scheme) (l : ℕ)
    (E : StackFiniteLocallyFreeModule (schemeStack F.scheme)) (r : ℕ)
    (hr : ∀ x t, (E.pullback x).rank t = r) (hV : ∀ x, V.rank x = r)
    (e : (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
      (stackFiniteLocallyFree_toEtale E) ≅ (normalChartEtaleModule F.scheme).obj V.obj)
    (a : Fin n → CohomologyRing F) (k : ℤ) :
    let M := stableMapDMRealization F n β
    let hM := stableMapDMRealization_dm F n β
    let p := schemeStackMap (Limits.WidePullback.π (fun _ : Fin n => F.over.hom) i)
    let ev := evaluationProductMorphism F n β
    let G := stackFiniteLocallyFree_pullback p E
    let hg := stackFiniteLocallyFree_pullback_rank p E r hr
    let T : Module.End ℚ CH[M] := DirectSum.toModule ℚ ℤ _ fun m =>
      (DirectSum.lof ℚ ℤ _ (m - (l : ℤ))).comp ((dmStackChernCharacter M hM).1
        (stackFiniteLocallyFree_pullback ev.left G) r
        (stackFiniteLocallyFree_pullback_rank ev.left G r hg) l m)
    ∀ x, qrrFlowEvaluationPairing F n β a (k - (l : ℤ)) (T x) =
      qrrFlowEvaluationPairing F n β (Function.update a i (a i * bundleChernCharacter F V l)) k x := by
  intro M hM p ev G hg T x
  let Fn := schemePower F.over n
  have hFnProps := schemePower_projective_integral F n
  let : IsLocallyNoetherian Fn.left := hFnProps.2.1
  let : IsSeparated Fn.hom := hFnProps.2.2.2.2.1
  let : LocallyOfFiniteType Fn.hom := hFnProps.2.2.2.1
  let : QuasiCompact Fn.hom := hFnProps.2.2.2.2.2
  let : Fn.left.Over (Spec (.of ℂ)) := ⟨Fn.hom⟩
  let : LocallyOfFiniteType (Fn.left ↘ Spec (.of ℂ)) := hFnProps.2.2.2.1
  let FnStack : StackOver (Spec (.of ℂ)) := ⟨schemeStack Fn.left, schemeStackMap Fn.hom⟩
  have hMprop := (stableMapDMRealization_properties.{0} F n β).2.2.2.2.2
  have hFn : IsDeligneMumford FnStack.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack FnStack ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack FnStack := schemeStackOver_dm_ft Fn
  have hEvProper : IsProperMorphismDMStacks hM hFn ev :=
    properDMStack_hom_isProper hM hFn hMprop ev
  let : AlgebraicGeometry.IsIntegral Fn.left := hFnProps.1
  let : IsProjective Fn.hom := hFnProps.2.2.1
  let c := fun j => DirectSum.component ℚ ℤ (fun m => rationalChowGroup M.X m) j
  let D := (dmStackChernCharacter M hM).1 (stackFiniteLocallyFree_pullback ev.left G) r
    (stackFiniteLocallyFree_pullback_rank ev.left G r hg) l k
  have hc : (c (k - (l : ℤ))).comp T = D.comp (c k) := by
    apply DirectSum.linearMap_ext
    intro m
    apply LinearMap.ext
    intro z
    dsimp only [c, T, LinearMap.comp_apply]
    rw [DirectSum.toModule_lof, LinearMap.comp_apply]
    by_cases h : m = k
    · subst m
      rw [DirectSum.component.lof_self, DirectSum.component.lof_self]
    have h' : m - (l : ℤ) ≠ k - (l : ℤ) := by omega
    simp only [DirectSum.component.of, dite_eq_right h, dite_eq_right h', map_zero]
  have hproj := dmStackChernCharacter_properPushforward hM hFn ev hEvProper G r hg l k (c k x)
  have h := LinearMap.congr_fun hc x
  dsimp only [LinearMap.comp_apply] at h
  let pair := fun z => totalMixedKroneckerPairing ℂ (TopCat.of (ComplexPoint Fn))
    (externalCupProduct ℂ n (schemePowerProjTop F.over n) a)
    (projectiveCycleClassTotal Fn (k - (l : ℤ))
      (LinearMap.lTensor ℚ (chowGroupSchemeStackHom ℂ Fn.left (k - (l : ℤ))).toIntLinearMap z))
  exact (congrArg pair ((congrArg (chowProperPushforward ℂ _ hM hFn ev hEvProper) h).trans
    hproj)).trans (qrrFlowGRRChernPairing i F V l E r hr hV e a k hFn
      (chowProperPushforward ℂ k hM hFn ev hEvProper (c k x)))

end HodgeAtoms
