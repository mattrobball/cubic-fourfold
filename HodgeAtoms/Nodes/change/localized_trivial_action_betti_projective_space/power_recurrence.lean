module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane.api
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.proj_product_chern_pow_step
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_projective_space.generation_equiv
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_projective_space.product_restriction
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_generation_step

public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_projective_space.hyperplane_step
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.chow_pushforward_comp_iso

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

theorem chowProperPushforward_through_hyperplane
    {K : Type} [Field K] {Q D P Y : StackOver (Spec (CommRingCat.of K))}
    (hQ : IsSeparatedDMFiniteType Q) (hD : IsSeparatedDMFiniteType D)
    (hP : IsSeparatedDMFiniteType P) (hY : IsSeparatedDMFiniteType Y)
    (e : StackOver.Hom Q D) (i : StackOver.Hom D P)
    (q : StackOver.Hom P Y) (q' : StackOver.Hom Q Y)
    (hpE : IsProperMorphismDMStacks hQ hD e) (hpI : IsProperMorphismDMStacks hD hP i)
    (cell : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := Q.X.toSchPseudofunctor) (G := Y.X.toSchPseudofunctor))
      (e.left.vcomp (i.left.vcomp q.left)) q'.left))
    (hp : IsProperMorphismDMStacks hP hY q) (hp' : IsProperMorphismDMStacks hQ hY q')
    (d : ℤ) (x : rationalChowGroup Q.X d) :
    chowProperPushforward K d hP hY q hp
      (chowProperPushforward K d hD hP i hpI (chowProperPushforward K d hQ hD e hpE x)) =
      chowProperPushforward K d hQ hY q' hp' x := by
    let g : StackOver.Hom D Y := (show D.toOver ⟶ Y.toOver from i ≫ q)
    have hg : IsProperMorphismDMStacks hD hY g := dmStackProperComposition hD hP hY i q hpI hp
    rw [chowProperPushforward_comp_eq_of_iso hQ hD hY e g q' hpE hg hp' cell d,
      chowProperPushforward_comp_eq_of_iso hD hP hY i q g hpI hp hg ⟨Iso.refl _⟩ d]
    rfl

theorem chowPowerRecurrence_of_hyperplane
    {K : Type} [Field K] {Q D P Y : StackOver (Spec (CommRingCat.of K))}
    (hQ : IsSeparatedDMFiniteType Q) (hD : IsSeparatedDMFiniteType D)
    (hP : IsSeparatedDMFiniteType P) (hY : IsSeparatedDMFiniteType Y)
    (e : StackOver.Hom Q D) (i : StackOver.Hom D P)
    (q : StackOver.Hom P Y) (q' : StackOver.Hom Q Y)
    (he : e.left.IsFiberwiseEquiv) (hpI : IsProperMorphismDMStacks hD hP i)
    (cell : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := Q.X.toSchPseudofunctor) (G := Y.X.toSchPseudofunctor))
      (e.left.vcomp (i.left.vcomp q.left)) q'.left))
    (n : ℕ)
    (p : StackInGroupoids.Hom P.X (projStack K (n + 1)).X)
    (p' : StackInGroupoids.Hom Q.X (projStack K n).X)
    (comm : e.left.vcomp (i.left.vcomp p) =
      p'.vcomp (schemeStackMap (AlgebraicGeometry.ProjectiveSpace.hyperplane n K)))
    (hq : IsFlatMorphismDMStacks q.left ∧ IsPureRelativeDimensionDMStacks q.left (n+1))
    (hq' : IsFlatMorphismDMStacks q'.left ∧ IsPureRelativeDimensionDMStacks q'.left n)
    (hf : IsFlatMorphismDMStacks (stackComp i q).left ∧
      IsPureRelativeDimensionDMStacks (stackComp i q).left n)
    :
    let L := rationalSectionPullbackTarget p hP.1 (projStack_dm K (n + 1)).1
      (stackFiniteLocallyFree_toEtale (stackProjSpaceO1 K (n + 1)))
    let M := rationalSectionPullbackTarget p' hQ.1 (projStack_dm K n).1
      (stackFiniteLocallyFree_toEtale (stackProjSpaceO1 K n))
    ∀ (hL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P.X.toSchPseudofunctor) L)
      (hM : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Q.X.toSchPseudofunctor) M)
      (_cap : ∀ (k : ℤ) (a : rationalChowGroup Y.X k),
      rationalChowReindex (by omega : k + ((n+1 : ℕ) : ℤ) - 1 = k + n)
        (@firstChernChowOperation K _ P hP L hL _
          (rationalChowFlatPullback hP hY q hq.1 (n+1) hq.2 k a)) =
        chowProperPushforward K (k+n) hD hP i hpI
          (rationalChowFlatPullback hD hY (stackComp i q) hf.1 n hf.2 k a)),
    ∃ T : ∀ d : ℤ, rationalChowGroup Q.X d →ₗ[ℚ] rationalChowGroup P.X d,
      (∀ (hp : IsProperMorphismDMStacks hP hY q) (hp' : IsProperMorphismDMStacks hQ hY q')
        (d : ℤ) (x : rationalChowGroup Q.X d),
        chowProperPushforward K d hP hY q hp (T d x) =
          chowProperPushforward K d hQ hY q' hp' x) ∧
      ∀ (r : ℕ) (k : ℤ) (a : rationalChowGroup Y.X k),
        rationalChowReindex (by omega : k + ((n+1 : ℕ) : ℤ) - ((r+1 : ℕ) : ℤ) = k + n - (r : ℤ))
          (@firstChernChowOperationIter K _ P hP L hL (r+1) _
            (rationalChowFlatPullback hP hY q hq.1 (n+1) hq.2 k a)) =
        T _ (@firstChernChowOperationIter K _ Q hQ M hM r _
          (rationalChowFlatPullback hQ hY q' hq'.1 n hq'.2 k a)) := by
  intro L M hL hM cap
  have line := projProduct_hyperplane_restriction_iso (K := K) n
    (P := P) (D := D) (Q := Q) hP hD hQ e.left i.left p p' comm
  have hc : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := Q.X.toSchPseudofunctor) (G := Y.X.toSchPseudofunctor))
      (e.left.vcomp (stackComp i q).left) q'.left) := by
    rw [stackComp_left]
    exact cell
  have hpE := (equiv_isProper_flat_pureDimensionZero hQ hD e he).1

  refine ⟨fun d => (chowProperPushforward K d hD hP i hpI).comp
    (chowProperPushforward K d hQ hD e hpE), ?_, ?_⟩
  · exact chowProperPushforward_through_hyperplane hQ hD hP hY e i q q' hpE hpI cell
  · intro r k a
    have eq := rationalChowFlatPullback_eq_pushforward_of_equiv hQ hD hY e he hpE (stackComp i q) q' hc
      hf.1 hq'.1 n hf.2 hq'.2 k a
    exact @firstChernChowOperationIter_hyperplane_step K _ Q D P
      hQ hD hP e i hpE hpI L M hL hM line (k + ((n+1 : ℕ) : ℤ)) (k + n) (by omega)
      (rationalChowFlatPullback hP hY q hq.1 (n+1) hq.2 k a)
      (rationalChowFlatPullback hQ hY q' hq'.1 n hq'.2 k a)
      ((cap k a).trans (congrArg (chowProperPushforward K (k+n) hD hP i hpI) eq)) r


set_option cleanup.letToHave false in
/-- The hyperplane pushforward from the smaller product preserves projection
to the base and increases the hyperplane exponent on pullbacks by one. -/
theorem projProduct_hyperplane_power_recurrence {K : Type} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K))) (hY : IsSeparatedDMFiniteType Y) (n : ℕ) :
    let P := StackOver.twoFibreProduct (toBaseHomL (projStack K (n + 1))) (toBaseHomL Y)
    let hP : IsSeparatedDMFiniteType P := twoFibreProduct_dmFiniteType hY (baseStackL_dm K)
      (projStack_dm K (n + 1)) (toBaseHomL Y) (toBaseHomL (projStack K (n + 1)))
    let p := StackOver.twoFibreProductFst (toBaseHomL (projStack K (n + 1))) (toBaseHomL Y)
    let q := StackOver.twoFibreProductSnd (toBaseHomL (projStack K (n + 1))) (toBaseHomL Y)
    let L₀ := stackFiniteLocallyFree_toEtale (stackProjSpaceO1 K (n + 1))
    let h₀ : TauCeti.SheafOfModules.IsInvertible L₀ :=
      etaleModuleHasRank_one_isInvertible L₀
        (stackFiniteLocallyFree_toEtale_hasRank (projStack_dm K (n + 1)).1 (stackProjSpaceO1 K (n + 1)) 1
          (stackProjSpaceO1_rank (n + 1)))
    let pL : StackInGroupoids.Hom P.X (projStack K (n + 1)).X := p.left
    let L := rationalSectionPullbackTarget pL hP.1 (projStack_dm K (n + 1)).1 L₀
    let hL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P.X.toSchPseudofunctor) L :=
      isInvertible_rationalSectionPullbackTarget pL hP.1 (projStack_dm K (n + 1)).1 L₀ h₀
    let Q := StackOver.twoFibreProduct (toBaseHomL (projStack K n)) (toBaseHomL Y)
    let hQ := twoFibreProduct_dmFiniteType hY (baseStackL_dm K) (projStack_dm K n)
      (toBaseHomL Y) (toBaseHomL (projStack K n))
    let p' := StackOver.twoFibreProductFst (toBaseHomL (projStack K n)) (toBaseHomL Y)
    let q' := StackOver.twoFibreProductSnd (toBaseHomL (projStack K n)) (toBaseHomL Y)
    let M₀ := stackFiniteLocallyFree_toEtale (stackProjSpaceO1 K n)
    let hM₀ : TauCeti.SheafOfModules.IsInvertible M₀ :=
      etaleModuleHasRank_one_isInvertible M₀
        (stackFiniteLocallyFree_toEtale_hasRank (projStack_dm K n).1 (stackProjSpaceO1 K n) 1
          (stackProjSpaceO1_rank n))
    let p'L : StackInGroupoids.Hom Q.X (projStack K n).X := p'.left
    let M := rationalSectionPullbackTarget p'L hQ.1 (projStack_dm K n).1 M₀
    let hM := isInvertible_rationalSectionPullbackTarget p'L hQ.1 (projStack_dm K n).1 M₀ hM₀
    let hq := projProductPr_flat_pureL K (n+1) Y hY
    let hq' := projProductPr_flat_pureL K n Y hY
    ∃ T : ∀ d : ℤ, rationalChowGroup Q.X d →ₗ[ℚ] rationalChowGroup P.X d,
      (∀ (hp : IsProperMorphismDMStacks hP hY q) (hp' : IsProperMorphismDMStacks hQ hY q')
        (d : ℤ) (x : rationalChowGroup Q.X d),
        chowProperPushforward K d hP hY q hp (T d x) =
          chowProperPushforward K d hQ hY q' hp' x) ∧
      ∀ (r : ℕ) (k : ℤ) (a : rationalChowGroup Y.X k),
        rationalChowReindex (by omega : k + ((n+1 : ℕ) : ℤ) - ((r+1 : ℕ) : ℤ) = k + n - (r : ℤ))
          (@firstChernChowOperationIter K _ P hP L hL (r+1) _
            (rationalChowFlatPullback hP hY q hq.1 (n+1) hq.2 k a)) =
        T _ (@firstChernChowOperationIter K _ Q hQ M hM r _
          (rationalChowFlatPullback hQ hY q' hq'.1 n hq'.2 k a)) := by
  intro P hP p q L₀ h₀ pL L hL Q hQ p' q' M₀ hM₀ p'L M hM hq hq'
  let H₀ : ClosedSubstack (projStack K (n + 1)).X :=
    Classical.choose (closedSubstack_of_isClosedImmersion
      (AlgebraicGeometry.ProjectiveSpace.hyperplane n K))
  let H := H₀.inverseImage p.left
  let i := H.inclusionOver P
  let hD := isSeparatedDMFiniteType_closedSubstack P hP H
  let hf := projProductHyperplane_pr_flat_pure n Y hY
  obtain ⟨e, he, cell, comm⟩ := projProduct_hyperplane_inverseImage_equiv K n Y
  exact @chowPowerRecurrence_of_hyperplane K _ Q (H.toStackOver P) P Y hQ hD hP hY e i q q' he
    (closedSubstack_inclusionOver_isProper hP H hD) cell n pL p'L comm hq hq' hf hL hM
    (firstChernChowOperation_projProduct_hyperplane_relation n Y hY)

end HodgeAtoms.Stack
