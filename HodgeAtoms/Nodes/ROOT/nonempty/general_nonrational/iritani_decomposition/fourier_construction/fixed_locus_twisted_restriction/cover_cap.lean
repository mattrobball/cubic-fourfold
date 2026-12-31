module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_projective_space.power_push
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cycle_ext
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.chow_proper_pushforward_iso_congr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

/-- For a cycle mapping to a multiple of a projective product lift, the pulled-back
hyperplane caps project to zero below top power and to the same multiple at top power. -/
theorem bigJFixed_cover_cap
    (Y : StackOver (Spec (CommRingCat.of ℂ))) (hY : IsSeparatedDMFiniteType Y)
    (k : ℤ) (a : rationalChowGroup Y.X k) (n : ℕ) :
    let P := StackOver.twoFibreProduct (toBaseHomL (projStack ℂ n)) (toBaseHomL Y)
    let hP : IsSeparatedDMFiniteType P := twoFibreProduct_dmFiniteType hY (baseStackL_dm ℂ)
      (projStack_dm ℂ n) (toBaseHomL Y) (toBaseHomL (projStack ℂ n))
    let p := StackOver.twoFibreProductFst (toBaseHomL (projStack ℂ n)) (toBaseHomL Y)
    let q := StackOver.twoFibreProductSnd (toBaseHomL (projStack ℂ n)) (toBaseHomL Y)
    let L₀ := stackFiniteLocallyFree_toEtale (stackProjSpaceO1 ℂ n)
    let h₀ : TauCeti.SheafOfModules.IsInvertible L₀ :=
      etaleModuleHasRank_one_isInvertible L₀
        (stackFiniteLocallyFree_toEtale_hasRank (projStack_dm ℂ n).1 (stackProjSpaceO1 ℂ n) 1
          (stackProjSpaceO1_rank n))
    let pL : StackInGroupoids.Hom P.X (projStack ℂ n).X := p.left
    let L := rationalSectionPullbackTarget pL hP.1 (projStack_dm ℂ n).1 L₀
    let hL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P.X.toSchPseudofunctor) L :=
      isInvertible_rationalSectionPullbackTarget pL hP.1 (projStack_dm ℂ n).1 L₀ h₀
    let hq := projProductPr_flat_pureL ℂ n Y hY
    let hp := projProductPr_isProper ℂ n Y hY
    ∀ {M : StackOver (Spec (CommRingCat.of ℂ))} (hM : IsSeparatedDMFiniteType M)
      (f : StackOver.Hom M P) (hf : IsProperMorphismDMStacks hM hP f)
      (ρ : StackOver.Hom M Y) (hρ : IsProperMorphismDMStacks hM hY ρ)
      (_ : Nonempty ((show M.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from ρ.left) ≅
        f.left.vcomp q.left))
      (N : SheafOfModules.{1} (structureSheaf M.X.toSchPseudofunctor))
      [hN : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf M.X.toSchPseudofunctor) N]
      (_ : N ≅ rationalSectionPullbackTarget f.left hM.1 hP.1 L)
      (d : ℚ) (m : ℤ) (hm : k + n = m) (y : rationalChowGroup M.X m),
      chowProperPushforward ℂ m hM hP f hf y = d • rationalChowReindex hm
        (rationalChowFlatPullback hP hY q hq.1 n hq.2 k a) →
      ∀ (r : ℕ), r ≤ n → ∀ (t : ℤ) (ht : m - r = t),
        chowProperPushforward ℂ t hM hY ρ hρ (rationalChowReindex ht
          (firstChernChowOperationIter M hM N r m y)) =
        if hr : r = n then d • rationalChowReindex (by omega : k = t) a else 0 := by
  intro P hP p q L₀ h₀ pL L hL hq hp M hM f hf ρ hρ hcomp N hN e d m hm y hy r hr t ht
  subst m
  rw [rationalChowReindex_rfl] at hy
  let fq := @CategoryStruct.comp (Over (schemeStack (Spec (CommRingCat.of ℂ)))) _
    M.toOver P.toOver Y.toOver f q
  have hfq : IsProperMorphismDMStacks hM hY fq := dmStackProperComposition hM hP hY f q hf hp
  have hcap := @bigJFixed_cap_push M P hM hP f hf N L hN hL e _ t r ht y
  have hproj := projProduct_hyperplane_power_push Y hY k a n r hr t ht
  rw [chowProperPushforward_iso_congr hM hY t ρ fq hρ hfq hcomp]
  refine (LinearMap.congr_fun (chowProperPushforward_comp ℂ t hM hP hY f q hf hp).2 _).trans ?_
  rw [LinearMap.comp_apply, hcap, hy, map_smul, map_smul, map_smul,
    chowProperPushforward_reindex hP hY q hp, hproj]
  split <;> simp

end HodgeAtoms
