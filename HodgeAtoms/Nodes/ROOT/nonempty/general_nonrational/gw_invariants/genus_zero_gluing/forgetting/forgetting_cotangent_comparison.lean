module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_marked_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_psi_twist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_marked_cartier_twist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_divisors
import HodgeAtoms.Nodes.def.first_chern_operation_dm_stacks.section_case_normalization_evaluation

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

/-- The cotangent comparison `ψ_i(new) = q^*ψ_i(old) + D_i` on Chow groups, with `D_i ∩ q^*α`
written as `σ_{i*} α`: for every `α ∈ CH_k(M_{0,n}(Y, β))_ℚ`,
`ψ_{i+1} ∩ q^*α = q^*(ψ_i ∩ α) + σ_{i*}α` in `CH_k(M_{0,n+1}(Y, β))_ℚ` (old marking `i` is
marking `i + 1` upstairs, after the new first marking). -/
@[blueprint "forgetting_cotangent_comparison"]
theorem forgettingCotangentComparison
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
      let toK : ∀ j : ℤ, j = k → rationalChowGroup M'.X j → rationalChowGroup M'.X k :=
        fun j h x => cast (congrArg (fun j' : ℤ => rationalChowGroup M'.X j') h) x
      toK _ (by omega)
          (stableMapPsiPower Y (n + 1) β i.succ 1 (k + ((1 : ℕ) : ℤ))
            (rationalChowFlatPullback hM' hM q flat 1 pure k α)) =
        toK _ (by omega)
          (rationalChowFlatPullback hM' hM q flat 1 pure (k - ((1 : ℕ) : ℤ))
            (stableMapPsiPower Y n β i 1 k α)) +
        chowProperPushforward ℂ k hM hM' (σ i) (hσ i) α := by
  intro M M' q σ hM hM' flat pure hσ i k α
  have hreg := (forgettingSectionDivisors Y n β hStable s hM hM').2.1 i
  obtain ⟨D, hD, ⟨e⟩⟩ := forgetting_marked_cartier_twist Y n β hStable i (s i)
    hM hM' flat pure (hσ i) hreg
  letI := StackEffectiveCartierDivisor.isInvertible_lineBundle hM'.1 D
  exact forgettingPsi_of_cartier_twist Y n β hStable i (s i) hM hM' flat pure
    (hσ i) hreg D hD
    (section_case_normalization_evaluation M' hM'
      (StackEffectiveCartierDivisor.lineBundle hM'.1 D)
      (StackEffectiveCartierDivisor.canonicalSection hM'.1 D)) e k α

end HodgeAtoms.Stack
