module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane.api
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.proj_product_chern_pow_step
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_projective_space.generation_equiv
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_projective_space.product_restriction
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_generation_step

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Generation on the smaller projective product implies generation on
the inverse image of the hyperplane by the restricted line. -/
theorem rationalChow_eq_top_projProductHyperplane {K : Type} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K))) (hY : IsSeparatedDMFiniteType Y) (n : ℕ)
    (ih :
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
      ∀ d, S d = ⊤) :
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
    let H₀ : ClosedSubstack (projStack K (n + 1)).X :=
      Classical.choose (closedSubstack_of_isClosedImmersion
        (AlgebraicGeometry.ProjectiveSpace.hyperplane n K))
    let H := H₀.inverseImage p.left
    let i := H.inclusionOver P
    let f := stackComp i q
    let hD := isSeparatedDMFiniteType_closedSubstack P hP H
    let hf := projProductHyperplane_pr_flat_pure n Y hY
    let iL : StackInGroupoids.Hom (H.toStackOver P).X P.X := i.left
    let N := rationalSectionPullbackTarget iL hD.1 hP.1 L
    let hN := isInvertible_rationalSectionPullbackTarget iL hD.1 hP.1 L hL
    ∀ T : ∀ d : ℤ, Submodule ℚ (rationalChowGroup (H.toStackOver P).X d),
      (∀ (k : ℤ) (a : rationalChowGroup Y.X k),
        rationalChowFlatPullback hD hY f hf.1 n hf.2 k a ∈ T (k + (n : ℤ))) →
      (∀ (d : ℤ) (x : rationalChowGroup (H.toStackOver P).X d), x ∈ T d →
        @firstChernChowOperation K _ (H.toStackOver P) hD N hN d x ∈ T (d - 1)) →
      ∀ d, T d = ⊤ := by
  intro P hP p q L₀ h₀ pL L hL H₀ H i f hD hf iL N hN
  let Q : StackOver (Spec (CommRingCat.of K)) := StackOver.twoFibreProduct (toBaseHomL (projStack K n)) (toBaseHomL Y)
  have hQ : IsSeparatedDMFiniteType Q := twoFibreProduct_dmFiniteType hY (baseStackL_dm K)
    (projStack_dm K n) (toBaseHomL Y) (toBaseHomL (projStack K n))
  let p' := StackOver.twoFibreProductFst (toBaseHomL (projStack K n)) (toBaseHomL Y)
  let q' := StackOver.twoFibreProductSnd (toBaseHomL (projStack K n)) (toBaseHomL Y)
  have hq' := projProductPr_flat_pureL K n Y hY
  obtain ⟨e, he, cell, comm⟩ := projProduct_hyperplane_inverseImage_equiv K n Y
  have hc : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := Q.X.toSchPseudofunctor) (G := Y.X.toSchPseudofunctor))
      (e.left.vcomp f.left) q'.left) := by
    dsimp only [f]
    rw [stackComp_left]
    exact cell
  let p'L : StackInGroupoids.Hom Q.X (projStack K n).X := p'.left
  let M₀ := stackFiniteLocallyFree_toEtale (stackProjSpaceO1 K n)
  have hM₀ : TauCeti.SheafOfModules.IsInvertible M₀ :=
    etaleModuleHasRank_one_isInvertible M₀
      (stackFiniteLocallyFree_toEtale_hasRank (projStack_dm K n).1 (stackProjSpaceO1 K n) 1
        (stackProjSpaceO1_rank n))
  have hQLine : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf Q.X.toSchPseudofunctor)
      (rationalSectionPullbackTarget p'L hQ.1 (projStack_dm K n).1 M₀) :=
    isInvertible_rationalSectionPullbackTarget p'L hQ.1 (projStack_dm K n).1 M₀ hM₀
  have line := projProduct_hyperplane_restriction_iso (K := K) n
    (P := P) (D := H.toStackOver P) (Q := Q) hP hD hQ e.left iL pL p'L comm
  exact @rationalChow_eq_top_of_equiv K _ Q (H.toStackOver P) Y hQ hD hY e he f q' hc hf.1 hq'.1 n hf.2 hq'.2
    N
    (rationalSectionPullbackTarget p'L hQ.1 (projStack_dm K n).1 M₀)
    hN hQLine line ih

end HodgeAtoms.Stack
