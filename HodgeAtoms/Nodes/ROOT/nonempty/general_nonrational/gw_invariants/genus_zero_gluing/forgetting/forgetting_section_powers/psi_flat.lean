module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_marked_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power
public import HodgeAtoms.Nodes.def.chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.def.chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.def.chow.stack_rational_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_cotangent_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.c1_powers
import HodgeAtoms.Nodes.def.chern_operations_dm_stacks.whitney_formula.segre_divisor.first_chern_twisting

public section
open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- The degree-one comparison and vanishing along the section imply the
flat-pullback identity for all positive powers of the surviving marking. -/
theorem forgetting_psi_powers_of_section_vanishing
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n)
    (s : ∀ i : Fin n, ForgettingMarkedSection Y n β hStable i) :
    let M := stableMapDMRealization Y n β
    let M' := stableMapDMRealization Y (n+1) β
    let q := (actualStabilizationStableRange Y n β hStable).2.val.2.1
    ∀ (hM : IsSeparatedDMFiniteType M) (hM' : IsSeparatedDMFiniteType M')
      (flat : IsFlatMorphismDMStacks q.left) (pure : IsPureRelativeDimensionDMStacks q.left 1)
      (hσ : ∀ i, IsProperMorphismDMStacks hM hM' (s i).hom) (i : Fin n),
      (∀ (d : ℤ) (x : rationalChowGroup M.X d),
        stableMapPsiPower Y (n+1) β i.succ 1 d
          (chowProperPushforward ℂ d hM hM' (s i).hom (hσ i) x) = 0) →
      ∀ (k : ℤ) (α : rationalChowGroup M.X k) (e : ℕ), (he : 1 ≤ e) →
        cast (congrArg (rationalChowGroup M'.X)
          (by omega : (k + ((1 : ℕ) : ℤ)) - (e : ℤ) = k - (e : ℤ) + ((1 : ℕ) : ℤ)))
          (stableMapPsiPower Y (n+1) β i.succ e (k + ((1 : ℕ) : ℤ))
            (rationalChowFlatPullback hM' hM q flat 1 pure k α)) =
        rationalChowFlatPullback hM' hM q flat 1 pure (k - (e : ℤ))
          (stableMapPsiPower Y n β i e k α) +
        cast (congrArg (rationalChowGroup M'.X)
          (by omega : k - ((e - 1 : ℕ) : ℤ) = k - (e : ℤ) + ((1 : ℕ) : ℤ)))
          (chowProperPushforward ℂ (k - ((e - 1 : ℕ) : ℤ)) hM hM' (s i).hom (hσ i)
            (stableMapPsiPower Y n β i (e-1) k α)) := by
  intro M M' q hM hM' flat pure hσ i kill k α e he
  let p := chosenStableMapMarkedCotangentPresentation Y n β hM.1
  let p' := chosenStableMapMarkedCotangentPresentation Y (n+1) β hM'.1
  let L := stableMapPsiPowerCotangentModule Y n β hM.1 p i
  let L' := stableMapPsiPowerCotangentModule Y (n+1) β hM'.1 p' i.succ
  have hL := stableMapPsiPowerCotangentModule_isInvertible Y n β hM.1 p i
  have hL' := stableMapPsiPowerCotangentModule_isInvertible Y (n+1) β hM'.1 p' i.succ
  let Q := fun d => rationalChowFlatPullback hM' hM q flat 1 pure d
  let S := fun d => chowProperPushforward ℂ d hM hM' (s i).hom (hσ i)
  rw [cast_eq_rationalChowReindex, cast_eq_rationalChowReindex,
    stableMapPsiPower_eq.{0,0} Y (n+1) β hM'.1,
    stableMapPsiPower_eq.{0,0} Y n β hM.1 i e,
    stableMapPsiPower_eq.{0,0} Y n β hM.1 i (e-1)]
  refine firstChernIter_powers hM hM' L hL L' hL' Q S ?_ ?_ k α e he
  · intro d x
    have cmp := forgettingCotangentComparison Y n β hStable s hM hM' flat pure hσ i d x
    dsimp only at cmp
    rw [cast_eq_rationalChowReindex, cast_eq_rationalChowReindex,
      stableMapPsiPower_eq.{0,0} Y (n+1) β hM'.1, stableMapPsiPower_eq.{0,0} Y n β hM.1,
      firstChernChowOperationIter_one_lof, firstChernChowOperationIter_one_lof] at cmp
    exact cmp
  · intro d x
    have h := kill d x
    rw [stableMapPsiPower_eq.{0,0} Y (n+1) β hM'.1, firstChernChowOperationIter_one_lof] at h
    exact h

end HodgeAtoms.Stack
