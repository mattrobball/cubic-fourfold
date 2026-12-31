module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators
import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_divisor.chow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_divisor.fiber_integral_rat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_divisor.section_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.unfold.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_marked_section_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_marked_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0

public section

open CategoryTheory AlgebraicGeometry
open scoped DirectSum

namespace HodgeAtoms

/-- The genus-zero descendant divisor equation. For a smooth connected projective complex
variety `Y`, a curve class `β ∈ H₂(Y(ℂ), ℤ)`, `n` markings with `(n, β)` stable
(`β ≠ 0` or `n ≥ 3`) and a class `D ∈ H²(Y(ℂ), ℚ)`, inserting `D` with no cotangent power at a
new first marking gives `(D · β)` times the correlator plus, for each marking `i` with
`b_i ≥ 1`, the correlator with `b_i` lowered by one and `α_i` replaced by `D ∪ α_i`. -/
@[blueprint "gw_descendant_divisor"]
theorem descendantDivisor
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hstable : β ≠ 0 ∨ 3 ≤ n) (b : Fin n → ℕ) :
    let TY : TopCat.{0} := TopCat.of (ComplexPoint Y.over)
    let H : ℕ → Type := fun r =>
      ↥(TY.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)
    let βℚ : AlgebraicTopology.Singular.Homology ℚ TY 2 :=
      (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 TY 2
        (HodgeAtoms.IntegralKronecker.homologyComparison TY 2 β)
    ∀ (D : H 2) (α : Fin n → ⨁ r : ℕ, H r),
      (descendantCorrelators Y (n + 1) (Fin.cons 0 b)).1 β
          (Fin.cons (DirectSum.of H 2 D) α) =
        (TY.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ 2 D).hom βℚ *
            (descendantCorrelators Y n b).1 β α +
          ∑ i : Fin n, if b i = 0 then 0 else
            (descendantCorrelators Y n (Function.update b i (b i - 1))).1 β
              (Function.update α i (DirectSum.of H 2 D * α i)) := by
  intro TY H βℚ D α
  classical
  let γ : Fin (n + 1) → ⨁ r : ℕ, H r := Fin.cons (DirectSum.of H 2 D) α
  have hsucc : descendantCycleDim Y (n + 1) (Fin.cons 0 b) β =
      descendantCycleDim Y n b β + 1 := by
    rw [descendantCycleDim_eq, descendantCycleDim_eq]
    dsimp only
    rw [Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ, Nat.cast_zero, zero_add, Nat.cast_add, Nat.cast_one]
    ring
  by_cases hneg : descendantCycleDim Y (n + 1) (Fin.cons 0 b) β < 0
  · rw [descendantCorrelators_one_apply_neg Y (n + 1) (Fin.cons 0 b) β γ hneg,
      descendantCorrelators_one_apply_neg Y n b β α (by omega), mul_zero, zero_add]
    symm
    apply Finset.sum_eq_zero
    intro i _
    split
    · rfl
    · rename_i hi
      exact descendantCorrelators_one_apply_neg Y n _ β _
        (by rw [descendantCycleDim_update_eq_cons Y n β b i hi]; exact hneg)
  obtain ⟨hM, hM', flat, pure, _, _, _, _⟩ := Stack.unitForgetting Y n β hstable
  have hForget : ∀ i : Fin n, Nonempty (Stack.ForgettingMarkedSection Y n β hstable i) := by
    intro i
    obtain ⟨σSlice, σ, hlift, hcoh⟩ := Stack.forgettingMarkedSection_exists Y n β hstable i
    exact ⟨⟨σ, σSlice, hlift, hcoh⟩⟩
  let s := fun i => Classical.choice (hForget i)
  have hσ := fun i => Stack.properDMStack_hom_isProper hM hM'
    (Stack.stableMapDMRealization_properties.{0} Y n β).2.2.2.2.2 (s i).hom
  let B := fun k : ℕ => Stack.rationalChowGroup (Stack.stableMapDMRealization Y (n + 1) β).X (k : ℤ)
  let term := fun (k : ℕ) (i : Fin n) => if b i = 0 then (0 : B k) else
    Stack.chowProperPushforward ℂ (k : ℤ) hM hM' (s i).hom (hσ i)
      (descendantPsiCapClass Y n β (Function.update b i (b i - 1)) (k : ℤ))
  have hsum (k : ℕ) (hk : descendantCycleDim Y (n + 1) (Fin.cons 0 b) β = Int.ofNat k) :
      descendantPairing Y (n + 1) β k γ (∑ i, term k i) =
        ∑ i : Fin n, if b i = 0 then 0 else
          (descendantCorrelators Y n (Function.update b i (b i - 1))).1 β
            (Function.update α i (DirectSum.of H 2 D * α i)) := by
    rw [(descendantPairing_sum_zero Y (n + 1) β k γ).2 Finset.univ (term k)]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : b i = 0
    · simp only [term, hi, ite_true]
      exact (descendantPairing_sum_zero Y (n + 1) β k γ).1
    · simp only [term, hi, ite_false]
      have hd : descendantCycleDim Y n (Function.update b i (b i - 1)) β = Int.ofNat k := by
        rw [descendantCycleDim_update_eq_cons Y n β b i hi, hk]
      rw [descendantCorrelator_eq_pairing Y n _ β _ k hd]
      exact descendantPairing_section_pushforward Y n β hstable i (s i) D α k hM hM' (hσ i) _
  by_cases hn : descendantCycleDim Y n b β < 0
  · have hd : descendantCycleDim Y (n + 1) (Fin.cons 0 b) β = Int.ofNat 0 := by
      change _ = (0 : ℤ)
      omega
    have hz (z : B 0) : descendantPairing Y (n + 1) β 0 γ z = 0 := by
      let drop : TopCat.of (ComplexPoint (schemePower Y.over (n + 1))) ⟶
          TopCat.of (ComplexPoint (schemePower Y.over n)) :=
        complexAnalytification.map (schemePowerDropFirst Y.over n)
      let f := Stack.schemePowerProjTop Y.over n
      let f' := Stack.schemePowerProjTop Y.over (n + 1)
      have hu : ordinaryCohomologyPullback ℚ (f' 0).hom (DirectSum.of H 2 D) =
          DirectSum.of _ 2 (TopCat.singularCohomologyMap (f' 0) 2 D) := by
        simpa only [DirectSum.lof_eq_of] using Stack.ordinaryCohomologyPullback_lof ℚ (f' 0) 2 D
      have hc : externalCupProduct ℚ (n + 1) f' γ =
          ordinaryCohomologyPullback ℚ (f' 0).hom (DirectSum.of H 2 D) *
          ordinaryCohomologyPullback ℚ drop.hom (externalCupProduct ℚ n f α) :=
        externalCupProduct_cons ℚ drop n f f' (schemePowerProjTop_tail Y n)
          (DirectSum.of H 2 D) α
      have hx : externalCupProduct ℚ (n + 1) (Stack.schemePowerProjTop Y.over (n + 1)) γ
          (2 * 0) = 0 := by
        rw [hc, hu]
        exact Stack.directSum_of_mul_apply_of_lt 2 (2 * 0) (by omega) _ _
      rw [descendantPairing_eq, hx, map_zero]
      rfl
    rw [descendantCorrelators_one_apply_neg Y n b β α hn, mul_zero, zero_add, ← hsum 0 hd,
      descendantCorrelator_eq_pairing Y (n + 1) (Fin.cons 0 b) β γ 0 hd, hz, hz]
  · obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hn)
    have hd' : descendantCycleDim Y (n + 1) (Fin.cons 0 b) β = Int.ofNat (d + 1) := by
      rw [hsucc, hd]
      rfl
    have hadd (x y : B (d + 1)) :
        descendantPairing Y (n + 1) β (d + 1) γ (x + y) =
          descendantPairing Y (n + 1) β (d + 1) γ x +
          descendantPairing Y (n + 1) β (d + 1) γ y := by
      rw [descendantPairing_eq, descendantPairing_eq, descendantPairing_eq]
      unfold Stack.evaluationCycleClass
      dsimp only
      rw [map_add, map_add, map_add, map_add]
    rw [← hsum (d + 1) hd', descendantCorrelator_eq_pairing Y n b β α d hd,
      descendantCorrelator_eq_pairing Y (n + 1) (Fin.cons 0 b) β γ (d + 1) hd']
    let pull : B (d + 1) := Stack.rationalChowFlatPullback hM' hM
      (Stack.actualStabilizationStableRange Y n β hstable).2.val.2.1 flat 1 pure (d : ℤ)
      (descendantPsiCapClass Y n β b (d : ℤ))
    have hchow : descendantPsiCapClass Y (n + 1) β (Fin.cons 0 b) ((d + 1 : ℕ) : ℤ) =
        pull + ∑ i, term (d + 1) i :=
      descendantPsiCapClass_divisor_chow Y n β hstable b s hM hM' flat pure hσ d
    rw [hchow, hadd]
    exact congrArg (· + descendantPairing Y (n + 1) β (d + 1) γ (∑ i, term (d + 1) i))
      (descendantPairing_flatPullback_divisor Y n β hstable hM hM' flat pure d
        (descendantPsiCapClass Y n β b (d : ℤ)) D α)

end HodgeAtoms
