module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.segre_operation_total
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.chern_rank_add_or_chow_vanish
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_whitney_descent
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_whitney_kernel_quotient
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_divisor.series
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale_hasRank
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank.api
import StacksFrontier.AlgebraicGeometry.Chow.SecondAdamsOperator
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.RingTheory.PowerSeries.Basic

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The product formula for total Segre series when the quotient has positive rank: induction on
the rank of the quotient, splitting off its tautological line on its projective bundle. -/
private theorem segreSeries_quotient_succ {K : Type u} [Field K] (n : ℕ) :
    ∀ (Y : StackOver (Spec (CommRingCat.of K)))
      (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
      (E' E E'' : StackFiniteLocallyFreeModule Y.X) (r' r : ℕ) (_ : r = r' + (n + 1))
      (hE' : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (E'.pullback x).rank t = r')
      (hE : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (E.pullback x).rank t = r)
      (hE'' : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (E''.pullback x).rank t = n + 1)
      (f : stackFiniteLocallyFree_toEtale E' ⟶ stackFiniteLocallyFree_toEtale E)
      (g : stackFiniteLocallyFree_toEtale E ⟶ stackFiniteLocallyFree_toEtale E'')
      (w : f ≫ g = 0) (_ : (ShortComplex.mk f g w).ShortExact),
      PowerSeries.mk (segreOperationTotal Y hY E r hE) =
        PowerSeries.mk (segreOperationTotal Y hY E' r' hE') *
          PowerSeries.mk (segreOperationTotal Y hY E'' (n + 1) hE'') := by
  induction n with
  | zero =>
    intro Y hY E' E E'' r' r hr hE' hE hE'' f g w hseq
    exact segreSeries_quotientLine Y hY E' E E'' r' r hr hE' hE hE'' f g w hseq
  | succ n ih =>
    intro Y hY E' E E'' r' r hr hE' hE hE'' f g w hseq
    subst hr
    obtain ⟨KQ, Q, hK, hQ, iK, qK, iE, qE, qQ, ⟨w0, hs0⟩, ⟨w1, hs1⟩, ⟨wT, hsT⟩⟩ :=
      segreWhitney_kernel_quotient_dm_stacks Y hY E' E E'' r' (n + 1) hE' hE hE'' f g w hseq
    refine (segreSeries_eq_mul_iff Y hY E' E E'' _ _ _ hE' hE hE'').2
      (segreWhitney_descent_dm_stacks Y hY E' E E'' _ _ (n + 1) hE' hE hE'' ?_)
    intro E''_et hE''_et P π hP
    refine (segreSeries_eq_mul_iff P hP _ _ _ _ _ _ _ _ _).1 ?_
    have h1 := ih P hP KQ (stackFiniteLocallyFree_pullback π.left E) Q (r' + 1) _ (by omega) hK
      (fun x t => hE ((Pseudofunctor.CoGrothendieck.map π.left).obj x) t) hQ _ _ w1 hs1
    have h2 := ih P hP (stackTautologicalLineSubbundle Y hY.1 E'' hE'').line
      (stackFiniteLocallyFree_pullback π.left E'') Q 1 _ (by omega)
      (stackTautologicalLineSubbundle Y hY.1 E'' hE'').line_rank_eq
      (fun x t => hE'' ((Pseudofunctor.CoGrothendieck.map π.left).obj x) t) hQ _ _ wT hsT
    have h3 := segreSeries_quotientLine P hP (stackFiniteLocallyFree_pullback π.left E') KQ
      (stackTautologicalLineSubbundle Y hY.1 E'' hE'').line r' (r' + 1) rfl
      (fun x t => hE' ((Pseudofunctor.CoGrothendieck.map π.left).obj x) t) hK
      (stackTautologicalLineSubbundle Y hY.1 E'' hE'').line_rank_eq _ _ w0 hs0
    exact h1.trans ((congrArg (· * _) h3).trans ((mul_assoc _ _ _).trans
      (congrArg (_ * ·) h2.symm)))

/-- Multiplicativity of the total Segre series along a short exact sequence of Cartesian finite
locally free modules on a separated finite-type Deligne–Mumford stack: if
`0 → E' → E → E'' → 0` is short exact on the small étale site, then
`s_t(E) = s_t(E') * s_t(E'')` as formal power series in the endomorphism ring of
`⨁_m CH_m(Y)_ℚ`. -/
@[blueprint "segre_whitney_dm_stacks"]
theorem segreWhitney_dm_stacks
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (E' E E'' : StackFiniteLocallyFreeModule Y.X) (r' r r'' : ℕ)
    (hE' : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (E'.pullback x).rank t = r')
    (hE : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (E.pullback x).rank t = r)
    (hE'' : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (E''.pullback x).rank t = r'')
    (f : stackFiniteLocallyFree_toEtale E' ⟶ stackFiniteLocallyFree_toEtale E)
    (g : stackFiniteLocallyFree_toEtale E ⟶ stackFiniteLocallyFree_toEtale E'')
    (w : f ≫ g = 0)
    (_ : (ShortComplex.mk f g w).ShortExact) :
    PowerSeries.mk (segreOperationTotal Y hY E r hE) =
      PowerSeries.mk (segreOperationTotal Y hY E' r' hE') *
        PowerSeries.mk (segreOperationTotal Y hY E'' r'' hE'') := by
  rename_i hseq
  rcases rankAddOrChowVanish_of_shortExact_dm_stacks Y hY E' E E'' r' r r'' hE' hE hE'' f g w
    hseq with hrank | hvan
  · cases r'' with
    | succ n =>
      exact segreSeries_quotient_succ n Y hY E' E E'' r' r hrank hE' hE hE'' f g w hseq
    | zero =>
      rw [segreSeries_rank_zero, mul_one]
      subst hrank
      cases r with
      | zero => exact (segreSeries_rank_zero Y hY E hE).trans (segreSeries_rank_zero Y hY E' hE').symm
      | succ n =>
        -- `E''` is zero, so `f` is invertible and `0 → E'' → E → E' → 0` is exact.
        have hzero : CategoryTheory.Limits.IsZero (stackFiniteLocallyFree_toEtale E'') := by
          apply Stacks.SheafOfModules.isZero_of_isFiniteLocallyFreeOfRank_zero
          exact ⟨(stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' 0 hE'').exists_frames⟩
        haveI : IsIso f := (ShortComplex.ShortExact.isIso_f_iff hseq).2 hzero
        have h := segreSeries_quotient_succ n Y hY E'' E E' 0 (n + 1) (by omega) hE'' hE hE' 0
          (inv f) (Limits.zero_comp)
          (ShortComplex.Splitting.ofIsZeroOfIsIso _ hzero (inferInstanceAs (IsIso (inv f)))).shortExact
        rw [segreSeries_rank_zero, one_mul] at h
        exact h
  · have : Subsingleton (DirectSum ℤ fun m => rationalChowGroup Y.X m) :=
      ⟨fun a b => DFinsupp.ext fun m => (hvan m).elim _ _⟩
    apply PowerSeries.ext
    intro k
    exact LinearMap.ext fun a => Subsingleton.elim _ _

end HodgeAtoms.Stack
