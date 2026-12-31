module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iter
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_first_chern
import HodgeAtoms.Nodes.«def».chow.refined_gysin_first_chern
import HodgeAtoms.Nodes.«def».chow.refined_gysin_segre.common_lift
import HodgeAtoms.Nodes.«def».chow.refined_gysin_segre.degree_transport

/-! # Refined Gysin pullback of a Segre expression -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Two classes that agree after transport to a common degree correspond under the transport
between their own degrees. -/
private theorem rationalChowReindex_eq_of_eq {X : StackInGroupoids.{u}} {m n k : ℤ}
    (h : m = k) (h' : n = k) (h'' : m = n) (x : rationalChowGroup X m) (y : rationalChowGroup X n)
    (e : rationalChowReindex h x = rationalChowReindex h' y) : rationalChowReindex h'' x = y := by
  subst h''
  subst h
  exact e.trans (rationalChowReindex_rfl y)

/-- Refined Gysin pullback takes the Segre expression `p_* (c₁(L)^e ∩ p^* x)` on the test stack
to the Segre expression of the base changes of `p` and `L`. -/
theorem refinedGysin_segreExpression {K : Type u} [Field K]
    {Y' Y Z P : StackOver (Spec (CommRingCat.of K))}
    (hY' : IsSeparatedDMFiniteType Y') (hY : IsSeparatedDMFiniteType Y)
    (hZ : IsSeparatedDMFiniteType Z) (hP : IsSeparatedDMFiniteType P)
    (i : StackOver.Hom Y' Y) (g : StackOver.Hom Z Y) (d : ℕ)
    (hi : IsStackRegularClosedImmersionOfCodimension d i.left)
    (p : StackOver.Hom P Z) (g₁ : StackOver.Hom P Y)
    (hg₁ : g₁ = (show P.toOver ⟶ Y.toOver from p ≫ g))
    (hW : IsSeparatedDMFiniteType (StackOver.twoFibreProduct g i))
    (hW₁ : IsSeparatedDMFiniteType (StackOver.twoFibreProduct g₁ i))
    (hp : IsProperMorphismDMStacks hP hZ p) (hf : IsFlatMorphismDMStacks p.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks p.left n)
    (L : StackFiniteLocallyFreeModule P.X)
    (hL : ∀ (x : P.X.toSchPseudofunctor.CoGrothendieck) (s : x.base), (L.pullback x).rank s = 1)
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale L)]
    [hLW : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf (StackOver.twoFibreProduct g₁ i).X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale
        (stackFiniteLocallyFree_pullback (StackOver.twoFibreProductFst g₁ i).left L))]
    (m : ℤ) (e : ℕ) (x : rationalChowGroup Z.X m)
    (h : m + (n : ℤ) - (e : ℤ) - (d : ℤ) = m - (d : ℤ) + (n : ℤ) - (e : ℤ)) :
    ∃ (q : StackOver.Hom (StackOver.twoFibreProduct g₁ i) (StackOver.twoFibreProduct g i))
      (hq : IsProperMorphismDMStacks hW₁ hW q) (hqf : IsFlatMorphismDMStacks q.left)
      (hqn : IsPureRelativeDimensionDMStacks q.left n),
      IsTwoCartesian q.left (StackOver.twoFibreProductFst g₁ i).left
        (StackOver.twoFibreProductFst g i).left p.left ∧
      rationalChowReindex h (refinedGysin hY' hY hZ i g d hi (m + (n : ℤ) - (e : ℤ))
          (chowProperPushforward K _ hP hZ p hp
            (firstChernChowOperationIter P hP (stackFiniteLocallyFree_toEtale L) e (m + (n : ℤ))
              (rationalChowFlatPullback hP hZ p hf n hn m x)))) =
        chowProperPushforward K _ hW₁ hW q hq
          (firstChernChowOperationIter (StackOver.twoFibreProduct g₁ i) hW₁
            (stackFiniteLocallyFree_toEtale
              (stackFiniteLocallyFree_pullback (StackOver.twoFibreProductFst g₁ i).left L)) e
            (m - (d : ℤ) + (n : ℤ))
            (rationalChowFlatPullback hW₁ hW q hqf n hqn (m - (d : ℤ))
              (refinedGysin hY' hY hZ i g d hi m x))) := by
  obtain ⟨q, hq, hqf, hqn, hsq, hproper, hflat⟩ := refinedGysin_proper_flat hY' hY hZ hP i g d hi
    p g₁ hg₁ hW hW₁ hp hf n hn (m + (n : ℤ) - (e : ℤ)) m
  refine ⟨q, hq, hqf, hqn, hsq, ?_⟩
  have he : m + (n : ℤ) - (e : ℤ) - (d : ℤ) = m + (n : ℤ) - (d : ℤ) - (e : ℤ) := by omega
  have h₁ : m - (d : ℤ) + (n : ℤ) = m + (n : ℤ) - (d : ℤ) := by omega
  have h₂ : m - (d : ℤ) + (n : ℤ) - (e : ℤ) = m + (n : ℤ) - (d : ℤ) - (e : ℤ) := by omega
  have key := rationalChowReindex_eq_of_eq he h₂ h _ _
    ((refinedGysin_firstChernIter hY' hY hP i g₁ d hi hW₁ L hL (m + (n : ℤ))
      (rationalChowFlatPullback hP hZ p hf n hn m x) e he).trans
    ((congrArg (firstChernChowOperationIter (StackOver.twoFibreProduct g₁ i) hW₁
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback
        (StackOver.twoFibreProductFst g₁ i).left L)) e (m + (n : ℤ) - (d : ℤ))) (hflat x)).trans
    (firstChernChowOperationIter_reindex (StackOver.twoFibreProduct g₁ i) hW₁
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback
        (StackOver.twoFibreProductFst g₁ i).left L)) e h₁ h₂ _)))
  exact (congrArg (rationalChowReindex h) (hproper _)).trans
    ((rationalChowReindex_properPushforward hW₁ hW q hq h _).trans
      (congrArg (chowProperPushforward K _ hW₁ hW q hq) key))

end HodgeAtoms.Stack
