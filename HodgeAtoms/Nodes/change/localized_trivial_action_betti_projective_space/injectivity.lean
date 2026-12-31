module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_projective_bundle
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

theorem chowPowerSum_injective_of_push {K : Type} [Field K]
    {P Y : StackOver (Spec (CommRingCat.of K))}
    (hP : IsSeparatedDMFiniteType P) (hY : IsSeparatedDMFiniteType Y)
    (q : StackOver.Hom P Y) (hqProper : IsProperMorphismDMStacks hP hY q)
    (hqFlat : IsFlatMorphismDMStacks q.left) (n : ℕ)
    (hqDim : IsPureRelativeDimensionDMStacks q.left n)
    (O1 : SheafOfModules.{1} (structureSheaf P.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P.X.toSchPseudofunctor) O1]
    (push : ∀ (k : ℤ) (a : rationalChowGroup Y.X k) (r : ℕ), r ≤ n →
      ∀ (t : ℤ) (h : k + (n : ℤ) - (r : ℤ) = t),
      rationalChowReindex h (chowProperPushforward K _ hP hY q hqProper
        (firstChernChowOperationIter P hP O1 r _
          (rationalChowFlatPullback hP hY q hqFlat n hqDim k a))) =
        if hr : r = n then rationalChowReindex (by omega : k = t) a else 0)
    (d : ℤ) :
  let term : ∀ j : Fin (n + 1),
      rationalChowGroup Y.X (d - (n : ℤ) + (j : ℤ)) →ₗ[ℚ] rationalChowGroup P.X d :=
    fun j =>
      (rationalChowReindex (X := P.X)
          (show d - (n : ℤ) + ((j : ℕ) : ℤ) + (n : ℤ) - ((j : ℕ) : ℤ) = d by omega)).comp
        ((firstChernChowOperationIter P hP O1 (j : ℕ) (d - (n : ℤ) + ((j : ℕ) : ℤ) + (n : ℤ))).comp
          (rationalChowFlatPullback hP hY q hqFlat n hqDim (d - (n : ℤ) + ((j : ℕ) : ℤ))))
  Function.Injective ((∑ j : Fin (n+1), (term j).comp (LinearMap.proj j)) :
    (∀ j : Fin (n+1), rationalChowGroup Y.X (d - (n : ℤ) + (j : ℤ))) →ₗ[ℚ]
    rationalChowGroup P.X d) := by
  intro term b b' hbb'
  let Φ : (∀ j : Fin (n + 1), rationalChowGroup Y.X (d - (n : ℤ) + (j : ℤ))) →ₗ[ℚ]
      rationalChowGroup P.X d :=
    ∑ j : Fin (n+1), (term j).comp (LinearMap.proj j)
  have hΦb : ∀ c, Φ c = ∑ j : Fin (n + 1), term j (c j) := by
    intro c
    have h1 : Φ = ∑ j : Fin (n + 1), (term j).comp (LinearMap.proj j) := rfl
    rw [h1]
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  have hΦ : Φ (b - b') = 0 := by rw [map_sub, sub_eq_zero]; exact hbb'
  have hstep (r : ℕ) (j : Fin (n + 1)) (hle : j.val + r ≤ n) :
      chowProperPushforward K (d - (r : ℤ)) hP hY q hqProper
        (firstChernChowOperationIter P hP O1 r d (term j (b j - b' j))) =
      if he : j.val + r = n then
        rationalChowReindex (by omega : d - (n : ℤ) + (j : ℤ) = d - (r : ℤ)) (b j - b' j)
      else 0 := by
      let m : ℤ := d - (n : ℤ) + ((j : ℕ) : ℤ)
      have hterm : term j (b j - b' j) = rationalChowReindex (X := P.X)
          (show m + (n : ℤ) - ((j : ℕ) : ℤ) = d by omega)
          (firstChernChowOperationIter P hP O1 (j : ℕ) (m + (n : ℤ))
            (rationalChowFlatPullback hP hY q hqFlat n hqDim m (b j - b' j))) := rfl
      rw [hterm]
      have ha1 : m + (n : ℤ) - ((j : ℕ) : ℤ) = d := by omega
      have ha1' : m + (n : ℤ) - ((j : ℕ) : ℤ) - (r : ℤ) = d - (r : ℤ) := by omega
      rw [firstChernChowOperationIter_reindex P hP O1 r ha1 ha1']
      rw [firstChernChowOperationIter_add P hP O1 r (j : ℕ) (m + (n : ℤ))
        (rationalChowFlatPullback hP hY q hqFlat n hqDim m (b j - b' j))]
      rw [rationalChowReindex_trans (X := P.X)
        (m := (m + (n : ℤ)) - (((j : ℕ) + r : ℕ) : ℤ))
        (n := m + (n : ℤ) - ((j : ℕ) : ℤ) - (r : ℤ)) (p := d - (r : ℤ))
        (show (m + (n : ℤ)) - (((j : ℕ) + r : ℕ) : ℤ) =
          m + (n : ℤ) - ((j : ℕ) : ℤ) - (r : ℤ) by push_cast; omega) ha1']
      rw [chowProperPushforward_reindex hP hY q hqProper]
      exact push m (b j - b' j) (j.val+r) hle _ _
  suffices key : ∀ u : ℕ, ∀ j : Fin (n+1), n - j.val < u → b j = b' j from
    funext fun j => key (n+1) j (by omega)
  intro u
  induction u with
  | zero => intro j hj; omega
  | succ u ih =>
    intro j hj
    let r := n - j.val
    have htop : j.val + r = n := by dsimp [r]; omega
    have hzero : chowProperPushforward K (d - (r : ℤ)) hP hY q hqProper
        (firstChernChowOperationIter P hP O1 r d (Φ (b - b'))) = 0 := by
      rw [hΦ, map_zero, map_zero]
    rw [hΦb, map_sum, map_sum, Finset.sum_eq_single j] at hzero
    · rw [Pi.sub_apply, hstep r j htop.le, dite_eq_left htop] at hzero
      have ht : d - (r : ℤ) = d - (n : ℤ) + (j : ℤ) := by omega
      have h := congrArg (rationalChowReindex (X := Y.X) ht) hzero
      rw [rationalChowReindex_trans, rationalChowReindex_rfl, map_zero] at h
      exact sub_eq_zero.mp h
    · intro l _ hl
      rw [Pi.sub_apply]
      by_cases h : j.val < l.val
      · rw [ih l (by omega), sub_self, map_zero, map_zero, map_zero]
      · have hne : l.val ≠ j.val := fun e => hl (Fin.ext e)
        rw [hstep r l (by omega), dite_eq_right (by omega)]
    · simp

end HodgeAtoms.Stack
