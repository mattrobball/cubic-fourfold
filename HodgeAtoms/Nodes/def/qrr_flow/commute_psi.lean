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

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.SchemeEtaleZariski
open scoped DirectSum

namespace HodgeAtoms.Stack

set_option linter.style.haveILetI false in
/-- The total index Chern character operation `ch_k(Rπ_* f^* V)` commutes with the `e`-th
psi-power operation `ψ_i^e` on the rational Chow groups of `M_{0,n}(F, β)`. -/
theorem stableMapIndexChernCharacterTotal_commute_psi
    (F : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint F.over))
    (V : FiniteLocallyFreeSheaf F.scheme) (k : ℕ) (i : Fin n) (e : ℕ) :
    stableMapIndexChernCharacterTotal n β ((normalChartEtaleModule F.scheme).obj V.obj)
      (zariskiEtaleModule_isFiniteLocallyFree F.scheme V) k *
      stableMapPsiPowerTotal F n β i e =
    stableMapPsiPowerTotal F n β i e *
      stableMapIndexChernCharacterTotal n β ((normalChartEtaleModule F.scheme).obj V.obj)
        (zariskiEtaleModule_isFiniteLocallyFree F.scheme V) k := by
  classical
  let M := stableMapDMRealization F n β
  let hY := stableMapDMRealization_dm F n β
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
  let L := stableMapPsiPowerCotangentModule F n β (stableMapDMRealization_dm F n β).1
    (chosenStableMapMarkedCotangentPresentation F n β
      (stableMapDMRealization_dm F n β).1) i
  haveI hLinv : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf M.X.toSchPseudofunctor) L :=
    stableMapPsiPowerCotangentModule_isInvertible F n β
      (stableMapDMRealization_dm F n β).1
      (chosenStableMapMarkedCotangentPresentation F n β
        (stableMapDMRealization_dm F n β).1) i
  obtain ⟨G, hGrank, hGiso⟩ := stackFiniteLocallyFree_ofEtale_rank_one hY.1 L
  let eG : stackFiniteLocallyFree_toEtale G ≅ L := hGiso.some
  have hGinv : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf M.X.toSchPseudofunctor) (stackFiniteLocallyFree_toEtale G) :=
    TauCeti.SheafOfModules.IsInvertible.of_iso.{1, 1, 1} eG.symm
  letI := hGinv
  let S_G := idxOp G 1 hGrank 1
  have hchar : ∀ (m : ℤ) (γ : rationalChowGroup M.X m),
      (dmStackChernCharacter M hY).1 G 1 hGrank 1 m γ =
        chernOperationsDMStacks M hY G 1 hGrank 1 m γ := by
    intro m γ
    haveI : IsMulCommutative (Algebra.adjoin ℚ
        (Set.range fun i : Fin 1 => chernOperationTotal M hY G 1 hGrank (i + 1))) := by
      apply Algebra.isMulCommutative_adjoin ℚ
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
      exact (chernOperationTotal_commute M hY G G 1 1 hGrank hGrank
        (a + 1) (b + 1)).eq
    rw [(dmStackChernCharacter_def M hY).1 G 1 hGrank 1 m]
    rw [TauCeti.chernCharacterPolynomial_one_right]
    rw [chernPolynomialOperation_apply]
    simp only [MvPolynomial.aeval_X]
    change DirectSum.component ℚ ℤ A (m - ((1 : ℕ) : ℤ))
      (chernOperationTotal M hY G 1 hGrank 1 (DirectSum.lof ℚ ℤ A m γ)) =
      chernOperationsDMStacks M hY G 1 hGrank 1 m γ
    rw [chernOperationTotal_lof, DirectSum.component.lof_self]
  have hSG_eq : S_G = chernOperationTotal M hY G 1 hGrank 1 := by
    apply DirectSum.linearMap_ext
    intro m
    apply LinearMap.ext
    intro γ
    change idxOp G 1 hGrank 1 (DirectSum.lof ℚ ℤ A m γ) =
      chernOperationTotal M hY G 1 hGrank 1 (DirectSum.lof ℚ ℤ A m γ)
    rw [show idxOp G 1 hGrank 1 (DirectSum.lof ℚ ℤ A m γ) =
        DirectSum.lof ℚ ℤ A (m - ((1 : ℕ) : ℤ))
          ((dmStackChernCharacter M hY).1 G 1 hGrank 1 m γ) from
      DirectSum.toModule_lof ℚ m γ]
    rw [chernOperationTotal_lof, hchar]
  have hcomm_E (E : StackFiniteLocallyFreeModule M.X) (r : ℕ)
      (hE : ∀ (x : M.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (E.pullback x).rank t = r) :
      Commute (idxOp E r hE k) S_G := by
    have hS : ∀ (m : ℤ) (γ : rationalChowGroup M.X m),
        idxOp E r hE k (DirectSum.lof ℚ ℤ A m γ) =
          DirectSum.lof ℚ ℤ A (m - (k : ℤ))
            ((dmStackChernCharacter M hY).1 E r hE k m γ) :=
      fun m γ => DirectSum.toModule_lof ℚ m γ
    have hT : ∀ (m : ℤ) (γ : rationalChowGroup M.X m),
        S_G (DirectSum.lof ℚ ℤ A m γ) =
          DirectSum.lof ℚ ℤ A (m - ((1 : ℕ) : ℤ))
            ((dmStackChernCharacter M hY).1 G 1 hGrank 1 m γ) :=
      fun m γ => DirectSum.toModule_lof ℚ m γ
    exact dmStackChernCharacter_total_commute M hY E G r 1 hE hGrank k 1
      (idxOp E r hE k) S_G hS hT
  have hP_eq : stableMapPsiPowerTotal F n β i e = S_G ^ e := by
    apply DirectSum.linearMap_ext
    intro m
    apply LinearMap.ext
    intro γ
    have hP_lof : stableMapPsiPowerTotal F n β i e (DirectSum.lof ℚ ℤ A m γ) =
        DirectSum.lof ℚ ℤ A (m - (e : ℤ)) (stableMapPsiPower F n β i e m γ) :=
      stableMapPsiPowerTotal_lof F n β i e m γ
    have hpow : S_G ^ e = (chernOperationTotal M hY G 1 hGrank 1) ^ e := by
      rw [hSG_eq]
    simp only [LinearMap.comp_apply]
    rw [hP_lof, hpow, chernOperationTotal_pow_apply M hY G hGrank e m γ]
    congr 1
    have hpsi := stableMapPsiPower_eq.{0, 0} F n β
      (stableMapDMRealization_dm F n β).1 i e m
    exact (LinearMap.congr_fun hpsi γ).trans
      (LinearMap.congr_fun
        (firstChernChowOperationIter_iso_congr M hY L
          (stackFiniteLocallyFree_toEtale G) eG.symm e m) γ)
  have hfinal : stableMapIndexChernCharacterTotal n β V' hV' k *
      stableMapPsiPowerTotal F n β i e =
      stableMapPsiPowerTotal F n β i e *
        stableMapIndexChernCharacterTotal n β V' hV' k := by
    rw [hP_eq, hI_eq]
    have hA : idxOp R.EA R.rankA R.rank_A k * (S_G ^ e) =
        (S_G ^ e) * idxOp R.EA R.rankA R.rank_A k :=
      ((hcomm_E R.EA R.rankA R.rank_A).pow_right e).eq
    have hB : idxOp R.EB R.rankB R.rank_B k * (S_G ^ e) =
        (S_G ^ e) * idxOp R.EB R.rankB R.rank_B k :=
      ((hcomm_E R.EB R.rankB R.rank_B).pow_right e).eq
    apply LinearMap.ext
    intro x
    have hAx : idxOp R.EA R.rankA R.rank_A k ((S_G ^ e) x) =
        (S_G ^ e) (idxOp R.EA R.rankA R.rank_A k x) := by
      simpa only [mul_apply_eq_comp] using LinearMap.congr_fun hA x
    have hBx : idxOp R.EB R.rankB R.rank_B k ((S_G ^ e) x) =
        (S_G ^ e) (idxOp R.EB R.rankB R.rank_B k x) := by
      simpa only [mul_apply_eq_comp] using LinearMap.congr_fun hB x
    simp only [mul_apply_eq_comp, LinearMap.sub_apply, hAx, hBx, map_sub]
  exact hfinal

end HodgeAtoms.Stack
