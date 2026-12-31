module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_marked_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.psi_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.psi_on_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.section_line_trivial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.section_line_other

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

/-- Restrictions to the section divisors and the powers formula. For `α ∈ CH_k(M_{0,n}(Y, β))_ℚ`:
`ψ_{i+1} ∩ σ_{i*}α = 0` (the new cotangent line is trivial on `D_i`); for `j ≠ i`,
`ψ_{j+1} ∩ σ_{i*}α = σ_{i*}(ψ_j ∩ α)`; the new marking has `ψ_0 ∩ σ_{i*}α = 0`; and for `e ≥ 1`,
`ψ_{i+1}^e ∩ q^*α = q^*(ψ_i^e ∩ α) + σ_{i*}(ψ_i^{e-1} ∩ α)`. -/
@[blueprint "forgetting_section_powers"]
theorem forgettingSectionPowers
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n)
    (s : ∀ i : Fin n, ForgettingMarkedSection Y n β hStable i) :
    let M := stableMapDMRealization Y n β
    let M' := stableMapDMRealization Y (n + 1) β
    let q := (actualStabilizationStableRange Y n β hStable).2.val.2.1
    let σ := fun i => (s i).hom
    ∀ (hM : IsSeparatedDMFiniteType M) (hM' : IsSeparatedDMFiniteType M')
      (flat : IsFlatMorphismDMStacks q.left) (pure : IsPureRelativeDimensionDMStacks q.left 1)
      (hσ : ∀ i, IsProperMorphismDMStacks hM hM' (σ i)) (i : Fin n) (k : ℤ)
      (α : rationalChowGroup M.X k),
      let toM' : ∀ j j' : ℤ, j = j' → rationalChowGroup M'.X j → rationalChowGroup M'.X j' :=
        fun j j' h x => cast (congrArg (fun l : ℤ => rationalChowGroup M'.X l) h) x
      let push : ∀ (l : ℕ) (j : Fin n), rationalChowGroup M.X (k - (l : ℤ)) →
          rationalChowGroup M'.X (k - (l : ℤ)) :=
        fun l j => chowProperPushforward ℂ (k - (l : ℤ)) hM hM' (σ j) (hσ j)
      stableMapPsiPower Y (n + 1) β i.succ 1 k (chowProperPushforward ℂ k hM hM' (σ i) (hσ i) α)
          = 0 ∧
      stableMapPsiPower Y (n + 1) β 0 1 k (chowProperPushforward ℂ k hM hM' (σ i) (hσ i) α)
          = 0 ∧
      (∀ j : Fin n, j ≠ i →
        stableMapPsiPower Y (n + 1) β j.succ 1 k
            (chowProperPushforward ℂ k hM hM' (σ i) (hσ i) α) =
          push 1 i (stableMapPsiPower Y n β j 1 k α)) ∧
      ∀ e : ℕ, (he : 1 ≤ e) →
        toM' _ (k - (e : ℤ) + ((1 : ℕ) : ℤ)) (by omega)
            (stableMapPsiPower Y (n + 1) β i.succ e (k + ((1 : ℕ) : ℤ))
              (rationalChowFlatPullback hM' hM q flat 1 pure k α)) =
          rationalChowFlatPullback hM' hM q flat 1 pure (k - (e : ℤ))
              (stableMapPsiPower Y n β i e k α) +
            toM' (k - ((e - 1 : ℕ) : ℤ)) (k - (e : ℤ) + ((1 : ℕ) : ℤ)) (by omega)
              (push (e - 1) i (stableMapPsiPower Y n β i (e - 1) k α)) := by
  refine fun hM hM' flat pure hσ i k α => ?_
  have ht := forgettingSection_line_trivial Y n β hStable i (s i) hM hM'
  have kill := stableMapPsiPower_push_of_trivial Y (n + 1) β hM hM' (s i).hom (hσ i)
    i.succ (ht i.succ (Or.inr rfl))
  refine ⟨kill k α, ?_, ?_, ?_⟩
  · exact stableMapPsiPower_push_of_trivial Y (n + 1) β hM hM' (s i).hom (hσ i)
      0 (ht 0 (Or.inl rfl)) k α
  · intro j hj
    exact stableMapPsiPower_push_of_line_iso Y n (n + 1) β hM hM' (s i).hom (hσ i) j j.succ
      (forgettingSection_line_other Y n β hStable i (s i) hM hM' j hj) k α
  · exact forgetting_psi_powers_of_section_vanishing Y n β hStable s hM hM' flat pure hσ i
      kill k α

end HodgeAtoms.Stack
