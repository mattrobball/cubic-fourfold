module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
import HodgeAtoms.Nodes.«def».chow.chow_proper_flat_positive_push.representable_proper_dm_morphism
import HodgeAtoms.Nodes.«def».chow.chow_proper_flat_positive_push.flat_positive_basis_push_zero
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.rational_equivalence_subspace.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.api
import Mathlib.RingTheory.RegularLocalRing.Defs

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Proper pushforward kills flat pullback when the pure relative dimension is positive. -/
@[blueprint "chow_proper_flat_positive_push"]
theorem chowProperPushforward_flatPullback_positive
    {K : Type u} [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (f : StackOver.Hom X Y) (proper : IsProperStack f.left) (flat : IsFlatMorphismDMStacks f.left)
    (r : ℕ) (positive : 0 < r) (pure : IsPureRelativeDimensionDMStacks f.left r) :
    ∃ hp : IsProperMorphismDMStacks hX hY f,
      ∀ (k : ℤ) (z : rationalChowGroup Y.X k),
        chowProperPushforward K (k + (r : ℤ)) hX hY f hp
          (rationalChowFlatPullback hX hY f flat r pure k z) = 0 := by
  classical
  have hp : IsProperMorphismDMStacks hX hY f := representableProperDM_morphism hX hY f proper
  refine ⟨hp, ?_⟩
  intro k z
  let flatC := flatPullbackCycleMap hX hY f flat r pure
    (flat_pullback_dimension_over_field K hX hY f flat r pure) k
  let pushC := cyclePushforward hX hY f hp (k + (r : ℤ))
  have hcycles : pushC.comp flatC = 0 := by
    apply Finsupp.lhom_ext
    intro w c
    have hs : Finsupp.single w c = c • Finsupp.single w (1 : ℚ) := by simp
    rw [hs, map_smul, map_smul]
    simp only [LinearMap.zero_apply, smul_zero]
    change c • pushC (flatC (Finsupp.single w 1)) = 0
    rw [flatPositiveBasisPushZero hX hY f hp flat r positive pure k w.1 w.2.1 w.2.2]
    simp
  let R := rationalEquivalenceSubspace K Y hY k
  let S := rationalEquivalenceSubspace K X hX (k + (r : ℤ))
  let T := rationalEquivalenceSubspace K Y hY (k + (r : ℤ))
  have hquot : ∀ x, (S.mapQ T pushC (by
      dsimp only [S]
      rw [rationalEquivalenceSubspace_eq]
      apply Submodule.span_le.mpr
      rintro _ ⟨W, hW, ν, g, rfl⟩
      exact principal_divisor_pushforward hX hY f hp (k + (r : ℤ)) W hW ν g))
        (FlatPullback K hX hY f flat r pure k x) = 0 := by
    intro x
    obtain ⟨a, rfl⟩ := R.mkQ_surjective x
    rw [FlatPullback_mkQ]
    change T.mkQ (pushC (flatC a)) = 0
    rw [show pushC (flatC a) = 0 from LinearMap.congr_fun hcycles a]
    exact map_zero _
  simp only [chowProperPushforward, rationalChowFlatPullback, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  exact (congrArg _ (hquot _)).trans (map_zero _)

end HodgeAtoms.Stack
