module

public import HodgeAtoms.Nodes.def.chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.def.chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.def.chow.principal_cartier_chow_intersection
import HodgeAtoms.Nodes.def.chow.chow_proper_flat_positive_push.flat_positive_basis_push_zero
import HodgeAtoms.Nodes.def.chow.stack_rational_pushforward.api.chow_proper_pushforward_def
import HodgeAtoms.Nodes.def.chow.stack_rational_flat_pullback.api.rational_chow_flat_pullback_def
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.api

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A proper flat morphism of DM stacks of positive pure relative dimension
kills pulled-back classes under pushforward, without a representability assumption. -/
theorem chowProperPushforward_flatPullback_positive_dm
    {K : Type u} [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (f : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY f)
    (hf : IsFlatMorphismDMStacks f.left) (r : ℕ) (hr : 0 < r)
    (hd : IsPureRelativeDimensionDMStacks f.left r) (k : ℤ) (z : rationalChowGroup Y.X k) :
    chowProperPushforward K (k + (r : ℤ)) hX hY f hp
      (rationalChowFlatPullback hX hY f hf r hd k z) = 0 := by
  classical
  obtain ⟨w, rfl⟩ := (rationalChowQuotientComparison Y hY k).exists.choose.surjective z
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  let pull := flatPullbackCycleMap hX hY f hf r hd
    (flat_pullback_dimension_over_field K hX hY f hf r hd) k
  let push := cyclePushforward hX hY f hp (k + (r : ℤ))
  have hz : push (pull a) = 0 := by
    induction a using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero]
    | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
    | single v c =>
      rw [← Finsupp.smul_single_one, map_smul, map_smul]
      have hv : push (pull (Finsupp.single v 1)) = 0 :=
        flatPositiveBasisPushZero hX hY f hp hf r hr hd k v.1 v.2.1 v.2.2
      rw [hv, smul_zero]
  rw [chowProperPushforward_def, rationalChowFlatPullback_def]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply, FlatPullback_mkQ, Submodule.mapQ_apply]
  dsimp only [push, pull] at hz
  rw [hz, Submodule.Quotient.mk_zero, map_zero]

end HodgeAtoms.Stack
