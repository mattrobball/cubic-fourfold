module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.dualizing_line
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.along_operators
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_psi_power_total
import HodgeAtoms.Nodes.«def».qrr_flow.grr.dualizing_powers.line_total
import HodgeAtoms.Nodes.«def».qrr_flow.grr.along_operators.api
import HodgeAtoms.Nodes.«def».qrr_flow.grr.along_operators.lof.api
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_psi_power_total.api
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_divisor.total_chow_group
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_cotangent_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_divisors
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_retraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation.api

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

open Stack QRR

set_option backward.isDefEq.respectTransparency false

local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "hM(" Y "," n "," β ")" => stableMapDMRealization_dm Y n β
set_option quotPrecheck false in
local notation "fg(" F "," n "," β "," s ")" =>
  (actualStabilizationStableRange F n β s).2.val.2.1

/-- The powers of a cotangent class are those of the first Chern class of the cotangent line. -/
theorem stableMapPsiPowerTotal_eq_line (F : SmoothProjectiveComplexVariety) (n : ℕ) (β : H₂(F))
    (i : Fin n) (e : ℕ) :
    let p := chosenStableMapMarkedCotangentPresentation F n β (hM(F,n,β)).1
    stableMapPsiPowerTotal F n β i e =
      qrrFlowGRRLineTotal hM(F,n,β) (stableMapPsiPowerCotangentModule F n β (hM(F,n,β)).1 p i)
        (stableMapPsiPowerCotangentModule_isInvertible F n β (hM(F,n,β)).1 p i) ^ e := by
  intro p
  refine DirectSum.linearMap_ext ℚ fun m => LinearMap.ext fun γ => ?_
  exact (stableMapPsiPowerTotal_lof F n β i e m γ).trans
    ((congrArg _ (LinearMap.congr_fun (stableMapPsiPower_eq.{0, 0} F n β (hM(F,n,β)).1 i e m) γ)).trans
      (qrrFlowGRRLineTotal_pow_lof hM(F,n,β) _ _ e m γ).symm)

/-- The powers of a cotangent class are the powers of the first one. -/
theorem stableMapPsiPowerTotal_eq_pow (F : SmoothProjectiveComplexVariety) (n : ℕ) (β : H₂(F))
    (i : Fin n) (e : ℕ) :
    stableMapPsiPowerTotal F n β i e = stableMapPsiPowerTotal F n β i 1 ^ e := by
  rw [stableMapPsiPowerTotal_eq_line F n β i e, stableMapPsiPowerTotal_eq_line F n β i 1, pow_one]

variable {F : SmoothProjectiveComplexVariety} {n : ℕ} {β : H₂(F)}
  {stable : β ≠ 0 ∨ 3 ≤ n} (σ : ∀ i : Fin n, ForgettingMarkedSection F n β stable i)
  (flat : IsFlatMorphismDMStacks fg(F,n,β,stable).left)
  (pure : IsPureRelativeDimensionDMStacks fg(F,n,β,stable).left 1)
  (hs : ∀ i, IsProperMorphismDMStacks hM(F,n,β) hM(F,n+1,β) (σ i).hom)

/-- The cotangent class at an old marking on a pulled back class. -/
theorem stableMapPsiPowerTotal_pull (i : Fin n) (x : CH[M(F,n,β)]) :
    stableMapPsiPowerTotal F (n+1) β i.succ 1
        (qrrFlowGRRPull hM(F,n+1,β) hM(F,n,β) fg(F,n,β,stable) flat 1 pure x) =
      qrrFlowGRRPull hM(F,n+1,β) hM(F,n,β) fg(F,n,β,stable) flat 1 pure
          (stableMapPsiPowerTotal F n β i 1 x) +
        qrrFlowGRRPush hM(F,n,β) hM(F,n+1,β) (σ i).hom (hs i) x := by
  have h : stableMapPsiPowerTotal F (n+1) β i.succ 1 ∘ₗ
        qrrFlowGRRPull hM(F,n+1,β) hM(F,n,β) fg(F,n,β,stable) flat 1 pure =
      qrrFlowGRRPull hM(F,n+1,β) hM(F,n,β) fg(F,n,β,stable) flat 1 pure ∘ₗ
          stableMapPsiPowerTotal F n β i 1 +
        qrrFlowGRRPush hM(F,n,β) hM(F,n+1,β) (σ i).hom (hs i) := by
    refine DirectSum.linearMap_ext ℚ fun m => LinearMap.ext fun γ => ?_
    change stableMapPsiPowerTotal F (n+1) β i.succ 1
        (qrrFlowGRRPull hM(F,n+1,β) hM(F,n,β) fg(F,n,β,stable) flat 1 pure
          (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup M(F,n,β).X d) m γ)) =
      qrrFlowGRRPull hM(F,n+1,β) hM(F,n,β) fg(F,n,β,stable) flat 1 pure
          (stableMapPsiPowerTotal F n β i 1
            (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup M(F,n,β).X d) m γ)) +
        qrrFlowGRRPush hM(F,n,β) hM(F,n+1,β) (σ i).hom (hs i)
          (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup M(F,n,β).X d) m γ)
    rw [qrrFlowGRRPull_lof, stableMapPsiPowerTotal_lof, stableMapPsiPowerTotal_lof,
      qrrFlowGRRPull_lof, qrrFlowGRRPush_lof]
    have hc := congrArg (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup M(F,n+1,β).X d) m)
      (forgettingCotangentComparison F n β stable σ hM(F,n,β) hM(F,n+1,β) flat pure hs i m γ)
    rw [map_add] at hc
    exact ((directSum_lof_cast (A := fun d => rationalChowGroup M(F,n+1,β).X d)
        (show m + ((1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) = m by omega) _).symm.trans hc).trans
      (congrArg (· + _) (directSum_lof_cast (A := fun d => rationalChowGroup M(F,n+1,β).X d)
        (show m - ((1 : ℕ) : ℤ) + ((1 : ℕ) : ℤ) = m by omega) _))
  exact LinearMap.congr_fun h x

include flat pure in
/-- The cotangent classes on the class of a section: that at the new marking and that at the marking
of the section vanish, and those at the other markings are the old ones. -/
theorem stableMapPsiPowerTotal_push (i : Fin n) (x : CH[M(F,n,β)]) :
    stableMapPsiPowerTotal F (n+1) β i.succ 1
        (qrrFlowGRRPush hM(F,n,β) hM(F,n+1,β) (σ i).hom (hs i) x) = 0 ∧
      stableMapPsiPowerTotal F (n+1) β 0 1
        (qrrFlowGRRPush hM(F,n,β) hM(F,n+1,β) (σ i).hom (hs i) x) = 0 ∧
      ∀ j : Fin n, j ≠ i → stableMapPsiPowerTotal F (n+1) β j.succ 1
        (qrrFlowGRRPush hM(F,n,β) hM(F,n+1,β) (σ i).hom (hs i) x) =
          qrrFlowGRRPush hM(F,n,β) hM(F,n+1,β) (σ i).hom (hs i)
            (stableMapPsiPowerTotal F n β j 1 x) := by
  have hp := fun (m : ℤ) (γ : rationalChowGroup M(F,n,β).X m) =>
    forgettingSectionPowers F n β stable σ hM(F,n,β) hM(F,n+1,β) flat pure hs i m γ
  induction x using DirectSum.induction_on with
  | zero => simp only [map_zero, implies_true, and_self]
  | add x y hx hy =>
    refine ⟨?_, ?_, fun j hj => ?_⟩
    · rw [map_add, map_add, hx.1, hy.1, add_zero]
    · rw [map_add, map_add, hx.2.1, hy.2.1, add_zero]
    · rw [map_add, map_add, map_add, map_add, hx.2.2 j hj, hy.2.2 j hj]
  | of m γ =>
    change stableMapPsiPowerTotal F (n+1) β i.succ 1
        (qrrFlowGRRPush hM(F,n,β) hM(F,n+1,β) (σ i).hom (hs i)
          (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup M(F,n,β).X d) m γ)) = 0 ∧
      stableMapPsiPowerTotal F (n+1) β 0 1
        (qrrFlowGRRPush hM(F,n,β) hM(F,n+1,β) (σ i).hom (hs i)
          (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup M(F,n,β).X d) m γ)) = 0 ∧
      ∀ j : Fin n, j ≠ i → stableMapPsiPowerTotal F (n+1) β j.succ 1
        (qrrFlowGRRPush hM(F,n,β) hM(F,n+1,β) (σ i).hom (hs i)
          (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup M(F,n,β).X d) m γ)) =
          qrrFlowGRRPush hM(F,n,β) hM(F,n+1,β) (σ i).hom (hs i)
            (stableMapPsiPowerTotal F n β j 1
              (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup M(F,n,β).X d) m γ))
    rw [qrrFlowGRRPush_lof]
    refine ⟨?_, ?_, fun j hj => ?_⟩
    · rw [stableMapPsiPowerTotal_lof]
      exact (congrArg _ (hp m γ).1).trans (map_zero _)
    · rw [stableMapPsiPowerTotal_lof]
      exact (congrArg _ (hp m γ).2.1).trans (map_zero _)
    · rw [stableMapPsiPowerTotal_lof, stableMapPsiPowerTotal_lof, qrrFlowGRRPush_lof]
      exact congrArg _ ((hp m γ).2.2.1 j hj)

/-- The class of the divisor of a section, as an operator on all rational Chow groups. -/
theorem QrrFlowGRRDualizingLine.exists_divisor_operators
    (Λ : QrrFlowGRRDualizingLine F n β stable σ) :
    ∃ D : Fin n → Module.End ℚ CH[M(F,n+1,β)],
      (∀ v, stableMapPsiPowerTotal F (n+1) β 0 1 v = Λ.operator v + ∑ i, D i v) ∧
      (∀ i v, D i (Λ.operator v) = Λ.operator (D i v)) ∧
      (∀ i j v, D i (stableMapPsiPowerTotal F (n+1) β j 1 v) =
        stableMapPsiPowerTotal F (n+1) β j 1 (D i v)) ∧
      ∀ i x, D i (qrrFlowGRRPull hM(F,n+1,β) hM(F,n,β) fg(F,n,β,stable) flat 1 pure x) =
        qrrFlowGRRPush hM(F,n,β) hM(F,n+1,β) (σ i).hom (hs i) x := by
  have hD : ∀ i, TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf M(F,n+1,β).X.toSchPseudofunctor)
      ((SheafOfModules.restrictScalars.{1} (structureSheafComparison M(F,n+1,β).X).inv).obj
        (StackEffectiveCartierDivisor.lineBundle (hM(F,n+1,β)).1 (Λ.divisor i))) := fun i =>
    isInvertible_restrictScalars_of_isIso _ _
      (hM := StackEffectiveCartierDivisor.isInvertible_lineBundle (hM(F,n+1,β)).1 (Λ.divisor i))
  let D := fun i => qrrFlowGRRLineTotal hM(F,n+1,β) _ (hD i)
  have chain : ∀ k : Fin (n+1), ∀ v, qrrFlowGRRLineTotal hM(F,n+1,β) _ (Λ.invertible k) v =
      Λ.operator v + ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k.val), D i v := by
    intro k v
    induction k using Fin.induction with
    | zero => rw [Λ.operator_eq]; simp
    | succ k ih =>
      have hf : Finset.univ.filter (fun i : Fin n => i.val < k.succ.val) =
          insert k (Finset.univ.filter (fun i : Fin n => i.val < k.castSucc.val)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.val_succ,
          Fin.val_castSucc, Fin.ext_iff]
        omega
      rw [qrrFlowGRRLineTotal_tensor hM(F,n+1,β) _ _ _ (Λ.invertible k.castSucc) (hD k)
        (Λ.invertible k.succ) (Λ.step k).some, LinearMap.add_apply, ih, hf,
        Finset.sum_insert (by simp), add_assoc, add_comm (D k v)]
  refine ⟨D, fun v => ?_, fun i v => ?_, fun i j v => ?_, fun i x => ?_⟩
  · have hl := chain (Fin.last n) v
    rw [Finset.filter_true_of_mem fun i _ => i.isLt] at hl
    rw [← hl, stableMapPsiPowerTotal_eq_line F (n+1) β 0 1, pow_one]
    refine LinearMap.congr_fun (qrrFlowGRRLineTotal_congr hM(F,n+1,β) _ _ _ _ ?_) v
    exact eqToIso (stableMapPsiPowerCotangentModule_def _ 0) ≪≫
      (SheafOfModules.restrictScalars.{1} (structureSheafComparison M(F,n+1,β).X).inv).mapIso
        Λ.last.some.symm
  · rw [Λ.operator_eq]
    exact qrrFlowGRRLineTotal_commute hM(F,n+1,β) _ _ _ _ v
  · rw [stableMapPsiPowerTotal_eq_line F (n+1) β j 1, pow_one]
    exact qrrFlowGRRLineTotal_commute hM(F,n+1,β) _ _ _ _ v
  · exact qrrFlowGRRLineTotal_section hM(F,n+1,β) hM(F,n,β) fg(F,n,β,stable) flat pure (σ i).hom
      (forgettingSection_retraction_iso F n β stable i (σ i)).some
      ((forgettingSectionDivisors F n β stable σ hM(F,n,β) hM(F,n+1,β)).2.1 i)
      (Λ.divisor i) (Λ.divisor_iff i) (hD i) (hs i) x

end HodgeAtoms
