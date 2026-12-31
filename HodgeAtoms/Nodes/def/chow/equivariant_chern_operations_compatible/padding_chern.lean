module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible.padding
public import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible.chern_split
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A finite locally free module on a finite-type stack over a quasi-compact base has bounded
rank. -/
@[blueprint "stack_locally_free_rank_bounded_finite_type"]
theorem stackFiniteLocallyFree_rank_bounded_of_finiteType {S : Scheme.{u}} [CompactSpace S]
    (Y : StackOver S) (h : dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (F : StackFiniteLocallyFreeModule Y.X) :
    ∃ R : ℕ, ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t ≤ R := by
  obtain ⟨-, A, hq, -⟩ := (dmFiniteTypeProperStacks_isFiniteTypeStack_iff Y).mp h
  have : CompactSpace A.U := QuasiCompact.compactSpace_of_compactSpace (Y.atlasStr A)
  exact stackFiniteLocallyFree_rank_bounded A F

/-- Padding up to a bound for the ranks gives a module of constant rank. -/
@[blueprint "stack_padding_rank_of_bound"]
theorem stackPadding_rank_of_bound {Z : StackInGroupoids.{u}}
    (F : StackFiniteLocallyFreeModule Z) (n : ℕ)
    (hn : ∀ (x : Z.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t ≤ n)
    (x : Z.toSchPseudofunctor.CoGrothendieck) (t : x.base) :
    ((stackPadding F n).pullback x).rank t = n :=
  (stackPadding_rank F n x t).trans (max_eq_right (hn x t))

variable {K : Type u} [Field K] {Y : StackOver (Spec (CommRingCat.of K))}
  {hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
    dmFiniteTypeProperStacks.IsFiniteTypeStack Y}

/-- A padding step by a rank line with trivial total Chern class does not change the total Chern
class. -/
private theorem chernTotalSeries_stackPadding_step (F : StackFiniteLocallyFreeModule Y.X)
    (n rM a b : ℕ)
    (hM : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      ((stackRankLine F n).pullback x).rank t = rM)
    (ha : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      ((stackPadding F n).pullback x).rank t = a)
    (hb : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      ((stackPadding F (n + 1)).pullback x).rank t = b)
    (h1 : chernTotalSeries Y hY (stackRankLine F n) rM hM = 1) :
    chernTotalSeries Y hY (stackPadding F (n + 1)) b hb =
      chernTotalSeries Y hY (stackPadding F n) a ha := by
  obtain ⟨i, q, r, s, e1, e2, e3, e4⟩ := stackPadding_succ_splitting F n
  refine (chernTotalSeries_split (hY := hY) (stackRankLine F n) (stackPadding F (n + 1))
    (stackPadding F n) rM b a hM hb ha i q r s e1 e2 e3 e4).trans ?_
  rw [h1, one_mul]

/-- The total Chern class of the padded module does not depend on the bound. -/
@[blueprint "chern_total_series_padding_bound"]
theorem chernTotalSeries_stackPadding_bound (F : StackFiniteLocallyFreeModule Y.X) (m n : ℕ)
    (hm : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t ≤ m)
    (hn : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t ≤ n) :
    chernTotalSeries Y hY (stackPadding F m) m (stackPadding_rank_of_bound F m hm) =
      chernTotalSeries Y hY (stackPadding F n) n (stackPadding_rank_of_bound F n hn) := by
  have up : ∀ (m n : ℕ) (hmn : m ≤ n)
      (hm : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (F.pullback x).rank t ≤ m),
      chernTotalSeries Y hY (stackPadding F n) n
          (stackPadding_rank_of_bound F n fun x t => (hm x t).trans hmn) =
        chernTotalSeries Y hY (stackPadding F m) m (stackPadding_rank_of_bound F m hm) := by
    intro m n hmn hm
    induction n, hmn using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      have hk' : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
          (F.pullback x).rank t ≤ k := fun x t => (hm x t).trans hk
      have hM : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
          ((stackRankLine F k).pullback x).rank t = 1 := fun x t =>
        (stackRankLine_rank F k x t).trans (ite_eq_left (hk' x t))
      obtain ⟨e⟩ := stackRankLine_iso_unit F k hk'
      exact (chernTotalSeries_stackPadding_step F k 1 k (k + 1) hM
        (stackPadding_rank_of_bound F k hk') _
        (chernTotalSeries_eq_one_of_iso_unit _ 1 hM e)).trans ih
  rcases le_total m n with h | h
  · exact (up m n h hm).symm
  · exact up n m h hn

/-- Padding a module of constant rank up to its rank does not change its total Chern class. -/
@[blueprint "chern_total_series_padding_rank"]
theorem chernTotalSeries_stackPadding_of_rank (F : StackFiniteLocallyFreeModule Y.X) (r : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = r) :
    chernTotalSeries Y hY (stackPadding F r) r
        (stackPadding_rank_of_bound F r fun x t => (hF x t).le) =
      chernTotalSeries Y hY F r hF := by
  have hrank : ∀ n, n ≤ r → ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      ((stackPadding F n).pullback x).rank t = r := fun n hn x t => by
    rw [stackPadding_rank, hF x t, max_eq_left hn]
  have up : ∀ n (hn : n ≤ r),
      chernTotalSeries Y hY (stackPadding F n) r (hrank n hn) =
        chernTotalSeries Y hY F r hF := by
    intro n
    induction n with
    | zero =>
      exact fun _ => chernTotalSeries_congr_iso _ _ _ _ _ _
        (eqToIso (congrArg StackFiniteLocallyFreeModule.carrier (stackPadding_zero F)))
    | succ k ih =>
      intro hk
      have hM : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
          ((stackRankLine F k).pullback x).rank t = 0 := fun x t =>
        (stackRankLine_rank F k x t).trans (ite_eq_right (by rw [hF x t]; omega))
      exact (chernTotalSeries_stackPadding_step F k 0 r r hM (hrank k (by omega)) _
        (chernTotalSeries_eq_one_of_rank_zero _ 0 hM hM)).trans (ih (by omega))
  exact up r le_rfl

/-- The total Chern class of the padding of a pulled-back module is that of the pulled-back
padding. -/
@[blueprint "chern_total_series_padding_pullback"]
theorem chernTotalSeries_stackPadding_pullback {W : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom Y.X W) (F : StackFiniteLocallyFreeModule W) (n a : ℕ)
    (ha : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      ((stackPadding (stackFiniteLocallyFree_pullback p F) n).pullback x).rank t = a)
    (hb : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      ((stackFiniteLocallyFree_pullback p (stackPadding F n)).pullback x).rank t = a) :
    chernTotalSeries Y hY (stackPadding (stackFiniteLocallyFree_pullback p F) n) a ha =
      chernTotalSeries Y hY (stackFiniteLocallyFree_pullback p (stackPadding F n)) a hb := by
  obtain ⟨e⟩ := stackPadding_pullback p F n
  exact chernTotalSeries_congr_iso _ _ _ _ _ _ e

end HodgeAtoms.Stack
