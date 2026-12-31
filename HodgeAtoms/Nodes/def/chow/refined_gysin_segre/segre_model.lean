module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iter
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.refined_gysin_segre.equivalence_over
import HodgeAtoms.Nodes.«def».chow.refined_gysin_segre.model_independence
import HodgeAtoms.Nodes.«def».chow.refined_gysin_segre.segre_expression
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_module_has_rank_one_is_invertible
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale_hasRank

/-! # Refined Gysin pullback of a Segre expression in any model of the base change -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Two flat proper models `q : A ⟶ W` and `p' : P' ⟶ W` of the same base change of `P`, with lines
that are both pulled back from the line of `M` on `P`, have the same Segre expressions. -/
private theorem segreExpression_eq_of_two_squares {K : Type u} [Field K]
    {W A P' : StackOver (Spec (CommRingCat.of K))} {P D : StackInGroupoids.{u}}
    (hW : IsSeparatedDMFiniteType W) (hP : IsDeligneMumford P)
    (hA : IsSeparatedDMFiniteType A) (hP' : IsSeparatedDMFiniteType P')
    (t : StackInGroupoids.Hom A.X P) (q : StackOver.Hom A W)
    (t' : StackInGroupoids.Hom P'.X P) (p' : StackOver.Hom P' W)
    {r : StackInGroupoids.Hom P D} {b : StackInGroupoids.Hom W.X D}
    (sq : IsTwoCartesian q.left t b r) (sq' : IsTwoCartesian t' p'.left r b)
    (n : ℕ) (hq : IsProperMorphismDMStacks hA hW q) (hp' : IsProperMorphismDMStacks hP' hW p')
    (hqf : IsFlatMorphismDMStacks q.left) (hqn : IsPureRelativeDimensionDMStacks q.left n)
    (hf' : IsFlatMorphismDMStacks p'.left) (hn' : IsPureRelativeDimensionDMStacks p'.left n)
    (M : StackFiniteLocallyFreeModule P)
    (L' : SheafOfModules.{u + 1} (structureSheaf P'.X.toSchPseudofunctor))
    [hLA : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf A.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback t M))]
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P'.X.toSchPseudofunctor) L']
    (hline : Nonempty (rationalSectionPullbackTarget t' hP'.1 hP
      (stackFiniteLocallyFree_toEtale M) ≅ L'))
    (a : ℤ) (e : ℕ) (y : rationalChowGroup W.X a) :
    chowProperPushforward K _ hA hW q hq
        (firstChernChowOperationIter A hA
          (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback t M)) e
          (a + (n : ℤ)) (rationalChowFlatPullback hA hW q hqf n hqn a y)) =
      chowProperPushforward K _ hP' hW p' hp'
        (firstChernChowOperationIter P' hP' L' e (a + (n : ℤ))
          (rationalChowFlatPullback hP' hW p' hf' n hn' a y)) := by
  obtain ⟨ε, hε, ⟨j, hj⟩, ⟨σ⟩⟩ := exists_equiv_over_of_isTwoCartesian t q t' p'
    (isTwoCartesian_swap sq) sq'
  exact (segreExpression_eq_of_equiv hW hP' hA p' q n hp' hq hf' hn' hqf hqn L' _ ε hε j hj
    (nonempty_iso_pullback_toEtale_of_twoIso hA.1 hP'.1 hP ε.left t' t σ M L' hline)
    a e y).symm

/-- `refinedGysin_segreExpression_model` when the line on `P` is the étale module of `M` and the
composite `P ⟶ Z ⟶ Y` has a name. -/
private theorem refinedGysin_segreExpression_model_aux {K : Type u} [Field K]
    {Y' Y Z P P' : StackOver (Spec (CommRingCat.of K))}
    (hY' : IsSeparatedDMFiniteType Y') (hY : IsSeparatedDMFiniteType Y)
    (hZ : IsSeparatedDMFiniteType Z) (hP : IsSeparatedDMFiniteType P)
    (i : StackOver.Hom Y' Y) (g : StackOver.Hom Z Y) (d : ℕ)
    (hi : IsStackRegularClosedImmersionOfCodimension d i.left)
    (hW : IsSeparatedDMFiniteType (StackOver.twoFibreProduct g i))
    (hP' : IsSeparatedDMFiniteType P')
    (p : StackOver.Hom P Z) (p' : StackOver.Hom P' (StackOver.twoFibreProduct g i))
    (hp : IsProperMorphismDMStacks hP hZ p) (hp' : IsProperMorphismDMStacks hP' hW p')
    (hf : IsFlatMorphismDMStacks p.left) (hf' : IsFlatMorphismDMStacks p'.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks p.left n)
    (hn' : IsPureRelativeDimensionDMStacks p'.left n)
    (g₁ : StackOver.Hom P Y) (hg₁ : g₁ = (show P.toOver ⟶ Y.toOver from p ≫ g))
    (M : StackFiniteLocallyFreeModule P.X)
    (hM : ∀ (x : P.X.toSchPseudofunctor.CoGrothendieck) (s : x.base), (M.pullback x).rank s = 1)
    (L' : SheafOfModules.{u + 1} (structureSheaf P'.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale M)]
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P'.X.toSchPseudofunctor) L']
    (hgp : ∃ gp : StackOver.Hom P' P,
      IsTwoCartesian gp.left p'.left p.left (StackOver.twoFibreProductFst g i).left ∧
      Nonempty (rationalSectionPullbackTarget gp.left hP'.1 hP.1
        (stackFiniteLocallyFree_toEtale M) ≅ L'))
    (m : ℤ) (e : ℕ) (x : rationalChowGroup Z.X m)
    (h : m + (n : ℤ) - (e : ℤ) - (d : ℤ) = m - (d : ℤ) + (n : ℤ) - (e : ℤ)) :
    rationalChowReindex h (refinedGysin hY' hY hZ i g d hi (m + (n : ℤ) - (e : ℤ))
        (chowProperPushforward K _ hP hZ p hp
          (firstChernChowOperationIter P hP (stackFiniteLocallyFree_toEtale M) e (m + (n : ℤ))
            (rationalChowFlatPullback hP hZ p hf n hn m x)))) =
      chowProperPushforward K _ hP' hW p' hp'
        (firstChernChowOperationIter P' hP' L' e (m - (d : ℤ) + (n : ℤ))
          (rationalChowFlatPullback hP' hW p' hf' n hn' (m - (d : ℤ))
            (refinedGysin hY' hY hZ i g d hi m x))) := by
  have hW₁ : IsSeparatedDMFiniteType (StackOver.twoFibreProduct g₁ i) :=
    twoFibreProduct_dmFiniteType hY' hY hP i g₁
  have hMW : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf (StackOver.twoFibreProduct g₁ i).X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale
        (stackFiniteLocallyFree_pullback (StackOver.twoFibreProductFst g₁ i).left M)) :=
    etaleModuleHasRank_one_isInvertible _ (stackFiniteLocallyFree_toEtale_hasRank hW₁.1 _ 1
      fun y s => hM ((Pseudofunctor.CoGrothendieck.map
        (StackOver.twoFibreProductFst g₁ i).left).obj y) s)
  exact (refinedGysin_segreExpression hY' hY hZ hP i g d hi p g₁ hg₁ hW hW₁ hp hf n hn M hM m e x
    h).elim fun q h₁ => h₁.elim fun hq h₂ => h₂.elim fun hqf h₃ => h₃.elim fun hqn h₄ =>
      hgp.elim fun gp h₅ => h₄.2.trans (segreExpression_eq_of_two_squares (hLA := hMW) hW hP.1 hW₁ hP'
        (StackOver.twoFibreProductFst g₁ i).left q gp.left p' h₄.1 h₅.1 n hq hp' hqf hqn hf' hn' M L' h₅.2
        (m - (d : ℤ)) e (refinedGysin hY' hY hZ i g d hi m x))

/-- Let `p' : P' ⟶ W` be any base change of `p : P ⟶ Z` to `W = Z ×_Y Y'` and let `L'` be the
pullback of the line `L` on `P`. Refined Gysin pullback takes the Segre expression of `p` and `L` to
the Segre expression of `p'` and `L'`. -/
theorem refinedGysin_segreExpression_model {K : Type u} [Field K]
    {Y' Y Z P P' : StackOver (Spec (CommRingCat.of K))}
    (hY' : IsSeparatedDMFiniteType Y') (hY : IsSeparatedDMFiniteType Y)
    (hZ : IsSeparatedDMFiniteType Z) (hP : IsSeparatedDMFiniteType P)
    (i : StackOver.Hom Y' Y) (g : StackOver.Hom Z Y) (d : ℕ)
    (hi : IsStackRegularClosedImmersionOfCodimension d i.left)
    (hW : IsSeparatedDMFiniteType (StackOver.twoFibreProduct g i))
    (hP' : IsSeparatedDMFiniteType P')
    (p : StackOver.Hom P Z) (p' : StackOver.Hom P' (StackOver.twoFibreProduct g i))
    (hp : IsProperMorphismDMStacks hP hZ p) (hp' : IsProperMorphismDMStacks hP' hW p')
    (hf : IsFlatMorphismDMStacks p.left) (hf' : IsFlatMorphismDMStacks p'.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks p.left n)
    (hn' : IsPureRelativeDimensionDMStacks p'.left n)
    (L : SheafOfModules.{u + 1} (structureSheaf P.X.toSchPseudofunctor))
    (L' : SheafOfModules.{u + 1} (structureSheaf P'.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P.X.toSchPseudofunctor) L]
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P'.X.toSchPseudofunctor) L']
    (hM : ∃ M : StackFiniteLocallyFreeModule P.X,
      (∀ (x : P.X.toSchPseudofunctor.CoGrothendieck) (s : x.base), (M.pullback x).rank s = 1) ∧
        L = stackFiniteLocallyFree_toEtale M)
    (hgp : ∃ gp : StackOver.Hom P' P,
      IsTwoCartesian gp.left p'.left p.left (StackOver.twoFibreProductFst g i).left ∧
      Nonempty (rationalSectionPullbackTarget gp.left hP'.1 hP.1 L ≅ L'))
    (m : ℤ) (e : ℕ) (x : rationalChowGroup Z.X m)
    (h : m + (n : ℤ) - (e : ℤ) - (d : ℤ) = m - (d : ℤ) + (n : ℤ) - (e : ℤ)) :
    rationalChowReindex h (refinedGysin hY' hY hZ i g d hi (m + (n : ℤ) - (e : ℤ))
        (chowProperPushforward K _ hP hZ p hp
          (firstChernChowOperationIter P hP L e (m + (n : ℤ))
            (rationalChowFlatPullback hP hZ p hf n hn m x)))) =
      chowProperPushforward K _ hP' hW p' hp'
        (firstChernChowOperationIter P' hP' L' e (m - (d : ℤ) + (n : ℤ))
          (rationalChowFlatPullback hP' hW p' hf' n hn' (m - (d : ℤ))
            (refinedGysin hY' hY hZ i g d hi m x))) := by
  obtain ⟨M, hM, hLM⟩ := hM
  subst hLM
  exact (⟨_, rfl⟩ : ∃ g₁ : StackOver.Hom P Y, g₁ = (show P.toOver ⟶ Y.toOver from p ≫ g)).elim
    fun g₁ hg₁ => refinedGysin_segreExpression_model_aux hY' hY hZ hP i g d hi hW hP' p p' hp hp'
      hf hf' n hn hn' g₁ hg₁ M hM L' hgp m e x h

end HodgeAtoms.Stack
