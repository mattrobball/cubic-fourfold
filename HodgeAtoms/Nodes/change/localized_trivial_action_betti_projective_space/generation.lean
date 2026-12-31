module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_projective_space.open_restriction
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.proj_product_chern_pow_step
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_projective_space.hyperplane_generation
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_generation_step
import HodgeAtoms.Nodes.def.chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.equiv_pushforward_pullback_cancel

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

private theorem generationStepReindex {K : Type} [Field K]
    (P Y : StackOver (Spec (CommRingCat.of K))) (hP : IsSeparatedDMFiniteType P) (hY : IsSeparatedDMFiniteType Y)
    (Z₀ : ClosedSubstack P.X) (hZ : IsSeparatedDMFiniteType (Z₀.toStackOver P)) (hU : IsSeparatedDMFiniteType (Z₀.openComplement P).1)
    (hi : IsProperMorphismDMStacks hZ hP (Z₀.inclusionOver P))
    (hj : IsFlatMorphismDMStacks (Z₀.openComplement P).2.left)
    (hjdim : IsPureRelativeDimensionDMStacks (Z₀.openComplement P).2.left 0)
    (m : ℕ) (pr : StackOver.Hom P Y) (hpr : IsFlatMorphismDMStacks pr.left)
    (hprdim : IsPureRelativeDimensionDMStacks pr.left (m + 1))
    (prZ : StackOver.Hom (Z₀.toStackOver P) Y) (hprZ : IsFlatMorphismDMStacks prZ.left)
    (hprZdim : IsPureRelativeDimensionDMStacks prZ.left m)
    (L : SheafOfModules.{1} (structureSheaf P.X.toSchPseudofunctor))
    [hL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P.X.toSchPseudofunctor) L]
    (hclaim : ∀ (e : ℤ) (a : rationalChowGroup Y.X e),
      rationalChowReindex (X := P.X) (show e + ((m + 1 : ℕ) : ℤ) - 1 = e + (m : ℤ) by omega)
        (firstChernChowOperation P hP L (e + ((m + 1 : ℕ) : ℤ))
          (rationalChowFlatPullback hP hY pr hpr (m + 1) hprdim e a)) =
          (chowProperPushforward K (e + (m : ℤ)) hZ hP (Z₀.inclusionOver P) hi
            (rationalChowFlatPullback hZ hY prZ hprZ m hprZdim e a)))
    (hopen : ∀ (e : ℤ) (x : rationalChowGroup P.X (e + ((m + 1 : ℕ) : ℤ))),
      ∃ a : rationalChowGroup Y.X e,
        rationalChowFlatPullback hU hP (Z₀.openComplement P).2 hj 0 hjdim _ x =
          rationalChowFlatPullback hU hP (Z₀.openComplement P).2 hj 0 hjdim _
            (rationalChowFlatPullback hP hY pr hpr (m + 1) hprdim e a))
    (hZgen :
      let inc : StackInGroupoids.Hom (Z₀.toStackOver P).X P.X := (Z₀.inclusionOver P).left
      ∀ T : ∀ d : ℤ, Submodule ℚ (rationalChowGroup (Z₀.toStackOver P).X d),
      (∀ (e : ℤ) (a : rationalChowGroup Y.X e),
        rationalChowFlatPullback hZ hY prZ hprZ m hprZdim e a ∈ T (e + (m : ℤ))) →
      (∀ (d : ℤ) (z : rationalChowGroup (Z₀.toStackOver P).X d), z ∈ T d →
        @firstChernChowOperation K _ (Z₀.toStackOver P) hZ
          (rationalSectionPullbackTarget inc hZ.1 hP.1 L)
          (isInvertible_rationalSectionPullbackTarget inc hZ.1 hP.1 L hL)
          d z ∈ T (d - 1)) →
      ∀ d, T d = ⊤)
    (S : ∀ d : ℤ, Submodule ℚ (rationalChowGroup P.X d))
    (hSpr : ∀ (e : ℤ) (a : rationalChowGroup Y.X e),
      rationalChowFlatPullback hP hY pr hpr (m + 1) hprdim e a ∈ S (e + ((m + 1 : ℕ) : ℤ)))
    (hSc : ∀ (d : ℤ) (x : rationalChowGroup P.X d), x ∈ S d →
      firstChernChowOperation P hP L d x ∈ S (d - 1)) :
    ∀ d, S d = ⊤ := by
    refine @rationalChow_eq_top_of_closedSubstack K _ P Y hP hY Z₀ hZ hU hi hj hjdim m
      pr hpr hprdim prZ hprZ hprZdim L hL ?_ hopen hZgen S hSpr hSc
    intro k a
    rw [← hclaim k a, rationalChowReindex_trans, rationalChowReindex_rfl]

/-- The flat pullbacks from Y generate the rational Chow groups of projective space
times Y under the first Chern operation of the hyperplane line. -/
theorem rationalChow_eq_top_projProduct {K : Type} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K))) (hY : IsSeparatedDMFiniteType Y) (n : ℕ) :
    let P := StackOver.twoFibreProduct (toBaseHomL (projStack K n)) (toBaseHomL Y)
    let hP : IsSeparatedDMFiniteType P := twoFibreProduct_dmFiniteType hY (baseStackL_dm K)
      (projStack_dm K n) (toBaseHomL Y) (toBaseHomL (projStack K n))
    let p := StackOver.twoFibreProductFst (toBaseHomL (projStack K n)) (toBaseHomL Y)
    let q := StackOver.twoFibreProductSnd (toBaseHomL (projStack K n)) (toBaseHomL Y)
    let hq := projProductPr_flat_pureL K n Y hY
    let L₀ := stackFiniteLocallyFree_toEtale (stackProjSpaceO1 K n)
    let h₀ : TauCeti.SheafOfModules.IsInvertible L₀ :=
      etaleModuleHasRank_one_isInvertible L₀
        (stackFiniteLocallyFree_toEtale_hasRank (projStack_dm K n).1 (stackProjSpaceO1 K n) 1
          (stackProjSpaceO1_rank n))
    let pL : StackInGroupoids.Hom P.X (projStack K n).X := p.left
    let L := rationalSectionPullbackTarget pL hP.1 (projStack_dm K n).1 L₀
    let hL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P.X.toSchPseudofunctor) L :=
      isInvertible_rationalSectionPullbackTarget pL hP.1 (projStack_dm K n).1 L₀ h₀
    ∀ S : ∀ d : ℤ, Submodule ℚ (rationalChowGroup P.X d),
      (∀ (k : ℤ) (a : rationalChowGroup Y.X k),
        rationalChowFlatPullback hP hY q hq.1 n hq.2 k a ∈ S (k + (n : ℤ))) →
      (∀ (d : ℤ) (x : rationalChowGroup P.X d), x ∈ S d →
        @firstChernChowOperation K _ P hP L hL d x ∈ S (d - 1)) →
      ∀ d, S d = ⊤ := by
  induction n with
  | zero =>
    intro P hP p q hq L₀ h₀ pL L hL S hS _ d
    apply Submodule.eq_top_iff'.mpr
    intro x
    have he := twoFibreProductSnd_zero_isFiberwiseEquiv Y
    have hp := (equiv_isProper_flat_pureDimensionZero hP hY q he).1
    have hmem : ∀ {a b : ℤ} (h : a = b) (z : rationalChowGroup P.X a),
        z ∈ S a → rationalChowReindex h z ∈ S b := by
      intro a b h z hz
      subst b
      rwa [rationalChowReindex_rfl]
    have h := hmem (Int.add_zero d) _ (hS d (chowProperPushforward K d hP hY q hp x))
    have eq := rationalChowFlatPullback_comp_pushforward_of_isEquivalence hP hY q
      ((StackInGroupoids.Hom.isFiberwiseEquiv_iff q.left).mp he) hp hq.1 hq.2 d x
    rw [eq] at h
    exact h
  | succ n ih =>
    intro P hP p q hq L₀ h₀ pL L hL
    let H₀ : ClosedSubstack (projStack K (n + 1)).X :=
      Classical.choose (closedSubstack_of_isClosedImmersion
        (AlgebraicGeometry.ProjectiveSpace.hyperplane n K))
    let H := H₀.inverseImage p.left
    let i := H.inclusionOver P
    let f := stackComp i q
    have hD := isSeparatedDMFiniteType_closedSubstack P hP H
    have hU := chowLocalizationOpenGood P H hP
    have hj := representableOpenImmersion_flat_pure_zero
      (H.openComplement P).2.left (chowLocalizationOpenComplementRepresentable P H)
    have hf := projProductHyperplane_pr_flat_pure n Y hY
    have onH := rationalChow_eq_top_projProductHyperplane Y hY n ih
    have onU := projProduct_restriction_eq_pullback Y hY n
    dsimp only at onU
    have cap := fun k a => firstChernChowOperation_projProduct_hyperplane_relation n Y hY k a
    dsimp only at cap
    refine @generationStepReindex K _ P Y hP hY H hD hU (closedSubstack_inclusionOver_isProper hP H hD)
      hj.1 hj.2 n q hq.1 hq.2 f hf.1 hf.2 L hL cap onU ?_
    with_reducible exact onH

end HodgeAtoms.Stack
