module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.formula.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_string.pairing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_dilaton.pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_dilaton.chow
import HodgeAtoms.Blueprint.Attr

public section

open CategoryTheory AlgebraicGeometry
open scoped DirectSum

namespace HodgeAtoms

/-- Cancellation of the section correction when the forgotten marking's `ψ₀` is applied
to the positive-power formula for `ψ_{i+1}`: for `e ≥ 1`, applying `ψ₀¹` to the transported
left-hand side of `forgetting_section_powers` clause (4) gives exactly `ψ₀¹` applied to
the flat pullback of the old `ψ_i^e`. The section term vanishes by clause (2). -/
private theorem descendantPsiZeroSectionCancellation
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n)
    (s : ∀ i : Fin n, Stack.ForgettingMarkedSection Y n β hStable i) :
    let M := Stack.stableMapDMRealization Y n β
    let M' := Stack.stableMapDMRealization Y (n + 1) β
    let q := (Stack.actualStabilizationStableRange Y n β hStable).2.val.2.1
    let σ := fun i => (s i).hom
    ∀ (hM : Stack.IsSeparatedDMFiniteType M) (hM' : Stack.IsSeparatedDMFiniteType M')
      (flat : Stack.IsFlatMorphismDMStacks q.left)
      (pure : Stack.IsPureRelativeDimensionDMStacks q.left 1)
      (hσ : ∀ i, Stack.IsProperMorphismDMStacks hM hM' (σ i)) (i : Fin n) (k : ℤ)
      (α : Stack.rationalChowGroup M.X k) (e : ℕ) (he : 1 ≤ e),
      let toM' : ∀ j j' : ℤ, j = j' →
          Stack.rationalChowGroup M'.X j → Stack.rationalChowGroup M'.X j' :=
        fun j j' h x => cast (congrArg (fun l : ℤ => Stack.rationalChowGroup M'.X l) h) x
      Stack.stableMapPsiPower Y (n + 1) β 0 1 (k - (e : ℤ) + ((1 : ℕ) : ℤ))
          (toM' _ (k - (e : ℤ) + ((1 : ℕ) : ℤ)) (by omega)
            (Stack.stableMapPsiPower Y (n + 1) β i.succ e (k + ((1 : ℕ) : ℤ))
              (Stack.rationalChowFlatPullback hM' hM q flat 1 pure k α))) =
        Stack.stableMapPsiPower Y (n + 1) β 0 1 (k - (e : ℤ) + ((1 : ℕ) : ℤ))
          (Stack.rationalChowFlatPullback hM' hM q flat 1 pure (k - (e : ℤ))
            (Stack.stableMapPsiPower Y n β i e k α)) := by
  intro M M' q σ hM hM' flat pure hσ i k α e he
  have hpow := (Stack.forgettingSectionPowers Y n β hStable s hM hM' flat pure hσ i k α).2.2.2 e he
  have hzero := (Stack.forgettingSectionPowers Y n β hStable s hM hM' flat pure hσ i
    (k - ((e - 1 : ℕ) : ℤ)) (Stack.stableMapPsiPower Y n β i (e - 1) k α)).2.1
  have hcast : ∀ {a b : ℤ} (hab : a = b) (x : Stack.rationalChowGroup M'.X a),
      Stack.stableMapPsiPower Y (n + 1) β 0 1 b
          (cast (congrArg (fun l : ℤ => Stack.rationalChowGroup M'.X l) hab) x)
        = cast (congrArg
            (fun l : ℤ => Stack.rationalChowGroup M'.X (l - ((1 : ℕ) : ℤ))) hab)
          (Stack.stableMapPsiPower Y (n + 1) β 0 1 a x) := by
    intro a b hab x
    subst hab
    rfl
  have hcast_zero : ∀ {a b : ℤ} (hab : a = b),
      cast (congrArg (fun l : ℤ => Stack.rationalChowGroup M'.X (l - ((1 : ℕ) : ℤ))) hab)
        (0 : Stack.rationalChowGroup M'.X (a - ((1 : ℕ) : ℤ))) = 0 := by
    intro a b hab
    subst hab
    rfl
  have hz : Stack.stableMapPsiPower Y (n + 1) β 0 1 (k - (e : ℤ) + ((1 : ℕ) : ℤ))
      (cast (congrArg (fun l : ℤ => Stack.rationalChowGroup M'.X l)
          (show k - ((e - 1 : ℕ) : ℤ) = k - (e : ℤ) + ((1 : ℕ) : ℤ) by omega))
        (Stack.chowProperPushforward ℂ (k - ((e - 1 : ℕ) : ℤ)) hM hM' (σ i) (hσ i)
          (Stack.stableMapPsiPower Y n β i (e - 1) k α))) = 0 := by
    have h1 := hcast (show k - ((e - 1 : ℕ) : ℤ) = k - (e : ℤ) + ((1 : ℕ) : ℤ) by omega)
      (Stack.chowProperPushforward ℂ (k - ((e - 1 : ℕ) : ℤ)) hM hM' (σ i) (hσ i)
        (Stack.stableMapPsiPower Y n β i (e - 1) k α))
    have h2 := congrArg (fun z : Stack.rationalChowGroup M'.X
          (k - ((e - 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) =>
        cast (congrArg (fun l : ℤ => Stack.rationalChowGroup M'.X (l - ((1 : ℕ) : ℤ)))
          (show k - ((e - 1 : ℕ) : ℤ) = k - (e : ℤ) + ((1 : ℕ) : ℤ) by omega)) z) hzero
    exact h1.trans (h2.trans
      (hcast_zero (show k - ((e - 1 : ℕ) : ℤ) = k - (e : ℤ) + ((1 : ℕ) : ℤ) by omega)))
  have step := congrArg
    (Stack.stableMapPsiPower Y (n + 1) β 0 1 (k - (e : ℤ) + ((1 : ℕ) : ℤ))) hpow
  rw [map_add] at step
  have step2 : Stack.stableMapPsiPower Y (n + 1) β 0 1 (k - (e : ℤ) + ((1 : ℕ) : ℤ))
        (Stack.rationalChowFlatPullback hM' hM q flat 1 pure (k - (e : ℤ))
          (Stack.stableMapPsiPower Y n β i e k α))
      + Stack.stableMapPsiPower Y (n + 1) β 0 1 (k - (e : ℤ) + ((1 : ℕ) : ℤ))
        (cast (congrArg (fun l : ℤ => Stack.rationalChowGroup M'.X l)
            (show k - ((e - 1 : ℕ) : ℤ) = k - (e : ℤ) + ((1 : ℕ) : ℤ) by omega))
          (Stack.chowProperPushforward ℂ (k - ((e - 1 : ℕ) : ℤ)) hM hM' (σ i) (hσ i)
            (Stack.stableMapPsiPower Y n β i (e - 1) k α)))
      = Stack.stableMapPsiPower Y (n + 1) β 0 1 (k - (e : ℤ) + ((1 : ℕ) : ℤ))
        (Stack.rationalChowFlatPullback hM' hM q flat 1 pure (k - (e : ℤ))
          (Stack.stableMapPsiPower Y n β i e k α)) := by
    rw [hz, add_zero]
  exact step.trans step2

/-- The genus-zero descendant dilaton equation. For a smooth connected projective complex
variety `Y`, a curve class `β ∈ H₂(Y(ℂ), ℤ)` and `n` markings with `(n, β)` stable
(`β ≠ 0` or `n ≥ 3`), inserting `ψ · 1` at a new first marking multiplies the descendant
correlator by `n - 2`. -/
@[blueprint "gw_descendant_dilaton"]
theorem descendantDilaton
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hstable : β ≠ 0 ∨ 3 ≤ n) (b : Fin n → ℕ)
    (α : Fin n → ⨁ r : ℕ, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)) :
    (descendantCorrelators Y (n + 1) (Fin.cons 1 b)).1 β (Fin.cons 1 α) =
      ((n : ℚ) - 2) * (descendantCorrelators Y n b).1 β α := by
  classical
  obtain ⟨hM, hM', flat, pure, proper, _, _, _⟩ :=
    HodgeAtoms.Stack.unitForgetting Y n β hstable
  have hdim := descendantCycleDim_cons_one Y n β b
  by_cases hneg : descendantCycleDim Y n b β < 0
  · rw [HodgeAtoms.descendantCorrelators_one_apply_neg Y (n + 1) (Fin.cons 1 b) β
      (Fin.cons 1 α) (by rw [hdim]; exact hneg)]
    rw [HodgeAtoms.descendantCorrelators_one_apply_neg Y n b β α hneg]
    ring
  · obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le
      (show (0 : ℤ) ≤ descendantCycleDim Y n b β by omega)
    have hd' : descendantCycleDim Y n b β = Int.ofNat d := by
      simpa only [← Int.ofNat_eq_natCast] using hd
    have hd1 : descendantCycleDim Y (n + 1) (Fin.cons 1 b) β = Int.ofNat d :=
      hdim.trans hd'
    rw [HodgeAtoms.descendantCorrelator_eq_pairing Y (n + 1) (Fin.cons 1 b) β
      (Fin.cons 1 α) d hd1]
    rw [HodgeAtoms.descendantPairing_projection Y n β hstable α d hM hM' flat pure proper
      (descendantPsiCapClass Y (n + 1) β (Fin.cons 1 b) (d : ℤ))]
    rw [descendantPsiCapClass_dilaton_chow Y n β hstable b hM hM' flat pure proper (d : ℤ)]
    rw [descendantPairing_smul Y n β d α ((n : ℚ) - 2)
      (descendantPsiCapClass Y n β b (d : ℤ))]
    rw [HodgeAtoms.descendantCorrelator_eq_pairing Y n b β α d hd']

end HodgeAtoms
