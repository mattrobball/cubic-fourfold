module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_principal_divisor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image

public section

open CategoryTheory AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- If a proper pushforward of one principal generator is a nonzero multiple of a nonzero
cycle, one principal generator on the target already gives a nonzero multiple of that cycle. -/
@[blueprint "principal_single_of_proper_multiple"]
theorem principalSingle_of_proper_multiple {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p)
    (k : ℤ) (W : IntegralClosedSubstack X)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (ν : normalizationDatum X W) (r : (substackFunctionField X W)ˣ)
    (β : rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2 k) (hβ : β ≠ 0)
    (b : ℚ) (hb : b ≠ 0)
    (h : cyclePushforward hX hY p hp k
      (cyclePushforward
        ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated, ν.sourceWhole.isFiniteType⟩
        hX (show ν.source.toOver ⟶ X.toOver from
          ν.nu ≫ ClosedSubstack.inclusionOver X W.W)
        (normalization_pushforward_proper X W ν) k
        (principalDivisor K X k W hW ν r)) = b • β) :
    ∃ (V : IntegralClosedSubstack Y)
      (hV : V.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
      (μ : normalizationDatum Y V) (f : (substackFunctionField Y V)ˣ)
      (a : ℚ), a ≠ 0 ∧
        cyclePushforward
          ⟨μ.sourceWhole.isDeligneMumford, μ.sourceWhole.isSeparated, μ.sourceWhole.isFiniteType⟩
          hY (show μ.source.toOver ⟶ Y.toOver from
            μ.nu ≫ ClosedSubstack.inclusionOver Y V.W)
          (normalization_pushforward_proper Y V μ) k
          (principalDivisor K Y k V hV μ f) = a • β := by
  obtain ⟨V, hWs, hVs, factor, hfactor, hcomm, hdense⟩ :=
    reducedImageFactorization hX hY p hp W
  have hne : b • β ≠ 0 := smul_ne_zero hb hβ
  have hV : V.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥ := by
    by_contra hn
    exact hne (h.symm.trans (principal_divisor_pushforward_of_image_dim_ne hX hY p hp k W
      hW ν r V hWs hVs factor hfactor hcomm hdense hn))
  obtain ⟨μ, f, c, hc⟩ := principal_divisor_pushforward_of_image_dim_eq hX hY p hp k W
    hW ν r V hWs hVs factor hfactor hcomm hdense hV
  rw [h] at hc
  have hc0 : c ≠ 0 := by
    intro he
    rw [he, zero_smul] at hc
    exact hne hc
  refine ⟨V, hV, μ, f, c⁻¹ * b, mul_ne_zero (inv_ne_zero hc0) hb, ?_⟩
  rw [mul_smul, hc, inv_smul_smul₀ hc0]

end HodgeAtoms.Stack
