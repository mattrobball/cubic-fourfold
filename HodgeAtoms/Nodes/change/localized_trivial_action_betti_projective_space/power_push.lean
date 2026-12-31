module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_projective_space.power_recurrence
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_projective_space.proper
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_projective_space.positive_push
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.proj_product_chern_pow_zero_base
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.def.first_chern_operation_dm_stacks.first_chern_chow_operation_iter.api
import HodgeAtoms.Nodes.def.chow.deformation_specialization_exists_public.rationalChowReindex.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

set_option cleanup.letToHave false in
theorem projProduct_hyperplane_power_push {K : Type} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K))) (hY : IsSeparatedDMFiniteType Y)
    (k : ℤ) (a : rationalChowGroup Y.X k) (n : ℕ) :
    let P := StackOver.twoFibreProduct (toBaseHomL (projStack K n)) (toBaseHomL Y)
    let hP : IsSeparatedDMFiniteType P := twoFibreProduct_dmFiniteType hY (baseStackL_dm K)
      (projStack_dm K n) (toBaseHomL Y) (toBaseHomL (projStack K n))
    let p := StackOver.twoFibreProductFst (toBaseHomL (projStack K n)) (toBaseHomL Y)
    let q := StackOver.twoFibreProductSnd (toBaseHomL (projStack K n)) (toBaseHomL Y)
    let L₀ := stackFiniteLocallyFree_toEtale (stackProjSpaceO1 K n)
    let h₀ : TauCeti.SheafOfModules.IsInvertible L₀ :=
      etaleModuleHasRank_one_isInvertible L₀
        (stackFiniteLocallyFree_toEtale_hasRank (projStack_dm K n).1 (stackProjSpaceO1 K n) 1
          (stackProjSpaceO1_rank n))
    let pL : StackInGroupoids.Hom P.X (projStack K n).X := p.left
    let L := rationalSectionPullbackTarget pL hP.1 (projStack_dm K n).1 L₀
    let hL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P.X.toSchPseudofunctor) L :=
      isInvertible_rationalSectionPullbackTarget pL hP.1 (projStack_dm K n).1 L₀ h₀
    let hq := projProductPr_flat_pureL K n Y hY
    let hp := projProductPr_isProper K n Y hY
    ∀ (r : ℕ), r ≤ n → ∀ (t : ℤ) (h : k + (n : ℤ) - (r : ℤ) = t),
      rationalChowReindex h (chowProperPushforward K _ hP hY q hp
        (@firstChernChowOperationIter K _ P hP L hL r _
          (rationalChowFlatPullback hP hY q hq.1 n hq.2 k a))) =
        if hr : r = n then rationalChowReindex (by omega : k = t) a else 0 := by
  induction n with
  | zero =>
    intro P hP p q L₀ h₀ pL L hL hq hp r hr t h
    obtain rfl := Nat.eq_zero_of_le_zero hr
    have ht : t = k := by omega
    subst ht
    rw [dite_eq_left rfl, rationalChowReindex_rfl, ← chowProperPushforward_reindex hP hY q hp,
      @firstChernChowOperationIter_zero K _ P hP L hL _ (by omega),
      ← rationalChowReindex_apply (by omega), rationalChowReindex_trans]
    exact chowProperPushforward_flatPullback_of_equiv hP hY q
      (twoFibreProductSnd_zero_isFiberwiseEquiv Y) hp hq.1 hq.2 _ a
  | succ n ih =>
    intro P hP p q L₀ h₀ pL L hL hq hp r hr t h
    cases r with
    | zero =>
      rw [dite_eq_right (Nat.succ_ne_zero _).symm, ← chowProperPushforward_reindex hP hY q hp,
        @firstChernChowOperationIter_zero K _ P hP L hL _ (by omega),
        ← rationalChowReindex_apply (by omega), rationalChowReindex_trans,
        chowProperPushforward_reindex hP hY q hp,
        chowProperPushforward_flatPullback_positive_dm hP hY q hp hq.1 (n+1) (Nat.succ_pos n)
          hq.2 k a, map_zero]
    | succ r =>
      obtain ⟨T, push, step⟩ := projProduct_hyperplane_power_recurrence Y hY n
      have e : k + ((n+1 : ℕ) : ℤ) - ((r+1 : ℕ) : ℤ) = k + (n : ℤ) - r := by omega
      have ht : k + (n : ℤ) - r = t := by omega
      rw [show h = e.trans ht from rfl, ← rationalChowReindex_trans e ht,
        ← chowProperPushforward_reindex hP hY q hp, step r k a,
        push hp (projProductPr_isProper K n Y hY)]
      have prev := ih r (by omega) t ht
      simpa only [Nat.succ.injEq] using prev

end HodgeAtoms.Stack
