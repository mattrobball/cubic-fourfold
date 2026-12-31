module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.segre_operation_total
public import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.RingTheory.PowerSeries.Basic
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.segre_operation_total.api
import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks.api
import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks.coeff_rank_one.api
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_whitney_etale_lift3
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_divisor.api
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_divisor.recurrence_algebra
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_divisor.quotient_line_recurrence
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank.api
import StacksFrontier.AlgebraicGeometry.Chow.SecondAdamsOperator

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- If `a'` and `a` agree in degree zero and satisfy `a'_{n+1} = a_{n+1} + a_n c`, then `a` is the
product of `a'` with the powers of `-c`. -/
theorem sum_antidiagonal_of_recurrence {R : Type*} [Ring R] (a a' : ℕ → R) (c : R)
    (h0 : a 0 = a' 0) (h : ∀ n, a' (n + 1) = a (n + 1) + a n * c) (k : ℕ) :
    a k = ∑ p ∈ Finset.antidiagonal k, a' p.1 * (-c) ^ p.2 := by
  induction k with
  | zero => rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, pow_zero, mul_one, h0]
  | succ k ih =>
    rw [Finset.Nat.sum_antidiagonal_succ', pow_zero, mul_one,
      Finset.sum_congr rfl fun p _ => show a' p.1 * (-c) ^ (p.2 + 1) = a' p.1 * (-c) ^ p.2 * -c by
        rw [pow_succ, mul_assoc], ← Finset.sum_mul, ← ih, h, mul_neg]
    exact (add_neg_cancel_right _ _).symm

section

variable {K : Type u} [Field K] (Y : StackOver (Spec (CommRingCat.of K)))
  (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
    dmFiniteTypeProperStacks.IsFiniteTypeStack Y)

/-- The total Segre operation of degree zero is the identity. -/
theorem segreOperationTotal_zero (F : StackFiniteLocallyFreeModule Y.X) (r : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = r) :
    segreOperationTotal Y hY F r hF 0 = 1 := by
  refine LinearMap.ext (directSum_eq_of_lof _ _ fun m γ => ?_)
  rw [segreOperationTotal_lof, segreOperationsDMStacks_zero_eq_id]
  exact directSum_lof_cast_id _ γ

/-- The total Segre series of a module of rank zero is one. -/
theorem segreSeries_rank_zero (F : StackFiniteLocallyFreeModule Y.X)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = 0) :
    PowerSeries.mk (segreOperationTotal Y hY F 0 hF) = 1 := by
  apply PowerSeries.ext
  intro k
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
  cases k with
  | zero => rw [segreOperationTotal_zero, if_pos rfl]
  | succ k =>
    rw [if_neg (Nat.succ_ne_zero k)]
    refine LinearMap.ext (directSum_eq_of_lof _ _ fun m γ => ?_)
    rw [segreOperationTotal_lof, segreOperationsDMStacks_zero_succ_eq_zero, LinearMap.zero_apply,
      map_zero, LinearMap.zero_apply]

/-- The product formula for total Segre series is the same as the graded product formula for the
Segre operations. -/
theorem segreSeries_eq_mul_iff (E' E E'' : StackFiniteLocallyFreeModule Y.X) (r' r r'' : ℕ)
    (hE' : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (E'.pullback x).rank t = r')
    (hE : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (E.pullback x).rank t = r)
    (hE'' : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (E''.pullback x).rank t = r'') :
    PowerSeries.mk (segreOperationTotal Y hY E r hE) =
        PowerSeries.mk (segreOperationTotal Y hY E' r' hE') *
          PowerSeries.mk (segreOperationTotal Y hY E'' r'' hE'') ↔
      ∀ (k : ℕ) (m : ℤ) (γ : rationalChowGroup Y.X m),
        DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) (m - (k : ℤ))
            ((segreOperationsDMStacks Y hY E r hE).2 k m γ) =
          ∑ p ∈ Finset.antidiagonal k,
            DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) (m - (p.2 : ℤ) - (p.1 : ℤ))
              ((segreOperationsDMStacks Y hY E' r' hE').2 p.1 (m - (p.2 : ℤ))
                ((segreOperationsDMStacks Y hY E'' r'' hE'').2 p.2 m γ)) := by
  have hterm : ∀ (p : ℕ × ℕ) (m : ℤ) (γ : rationalChowGroup Y.X m),
      (segreOperationTotal Y hY E' r' hE' p.1 * segreOperationTotal Y hY E'' r'' hE'' p.2)
          (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m γ) =
        DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) (m - (p.2 : ℤ) - (p.1 : ℤ))
          ((segreOperationsDMStacks Y hY E' r' hE').2 p.1 (m - (p.2 : ℤ))
            ((segreOperationsDMStacks Y hY E'' r'' hE'').2 p.2 m γ)) := fun p m γ => by
    rw [Module.End.mul_apply, segreOperationTotal_lof, segreOperationTotal_lof]
  constructor
  · intro h k m γ
    have hk := PowerSeries.ext_iff.1 h k
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul] at hk
    simp only [PowerSeries.coeff_mk] at hk
    have hl := LinearMap.congr_fun hk (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m γ)
    rw [segreOperationTotal_lof, LinearMap.sum_apply] at hl
    exact hl.trans (Finset.sum_congr rfl fun p _ => hterm p m γ)
  · intro h
    apply PowerSeries.ext
    intro k
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    simp only [PowerSeries.coeff_mk]
    refine LinearMap.ext (directSum_eq_of_lof _ _ fun m γ => ?_)
    rw [segreOperationTotal_lof, LinearMap.sum_apply, h k m γ]
    exact Finset.sum_congr rfl fun p _ => (hterm p m γ).symm

/-- The total Segre operations of a rank-one module are the powers of the negative of its first
Chern operation. -/
theorem segreOperationTotal_rank_one (F L : StackFiniteLocallyFreeModule Y.X)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = 1)
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale L)]
    (e : stackFiniteLocallyFree_toEtale F ≅ stackFiniteLocallyFree_toEtale L)
    (c : Module.End ℚ (DirectSum ℤ (rationalChowGroup Y.X)))
    (hc : ∀ (d : ℤ) (a : rationalChowGroup Y.X d),
      c (DirectSum.lof ℚ ℤ (rationalChowGroup Y.X) d a) =
        DirectSum.lof ℚ ℤ (rationalChowGroup Y.X) (d - 1)
          (firstChernChowOperation Y hY (stackFiniteLocallyFree_toEtale L) d a)) (j : ℕ) :
    segreOperationTotal Y hY F 1 hF j = (-c) ^ j := by
  refine LinearMap.ext (directSum_eq_of_lof _ _ fun m γ => ?_)
  have hneg : (-c) ^ j = ((-1 : ℚ) ^ j) • c ^ j := by
    rw [← neg_one_smul ℚ c, smul_pow]
  rw [segreOperationTotal_lof, segreOperationsDMStacks_coeff_rank_one Y hY F hF
    (stackFiniteLocallyFree_toEtale L) e j m γ, map_smul, hneg, LinearMap.smul_apply]
  exact congrArg (((-1 : ℚ) ^ j) • ·) (firstChernChowOperationIter_lof Y hY _ c hc j m γ)

/-- The product formula for total Segre series when the quotient has rank one. -/
theorem segreSeries_quotientLine (E' E L : StackFiniteLocallyFreeModule Y.X) (r' r : ℕ)
    (hr : r = r' + 1)
    (hE' : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (E'.pullback x).rank t = r')
    (hE : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (E.pullback x).rank t = r)
    (hL : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (L.pullback x).rank t = 1)
    (f : stackFiniteLocallyFree_toEtale E' ⟶ stackFiniteLocallyFree_toEtale E)
    (g : stackFiniteLocallyFree_toEtale E ⟶ stackFiniteLocallyFree_toEtale L)
    (w : f ≫ g = 0) (hseq : (ShortComplex.mk f g w).ShortExact) :
    PowerSeries.mk (segreOperationTotal Y hY E r hE) =
      PowerSeries.mk (segreOperationTotal Y hY E' r' hE') *
        PowerSeries.mk (segreOperationTotal Y hY L 1 hL) := by
  subst hr
  haveI iL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale L) := etaleModuleHasRank_one_isInvertible _
    (stackFiniteLocallyFree_toEtale_hasRank hY.1 L 1 hL)
  obtain ⟨c, hc⟩ := directSum_exists_shift (fun d => d - 1)
    (fun d => firstChernChowOperation Y hY (stackFiniteLocallyFree_toEtale L) d)
  beta_reduce at hc
  have hLc := segreOperationTotal_rank_one Y hY L L hL (Iso.refl _) c hc
  cases r' with
  | zero =>
    have hzero : IsZero (stackFiniteLocallyFree_toEtale E') := by
      apply Stacks.SheafOfModules.isZero_of_isFiniteLocallyFreeOfRank_zero
      exact ⟨(stackFiniteLocallyFree_toEtale_hasRank hY.1 E' 0 hE').exists_frames⟩
    haveI : IsIso g := (ShortComplex.ShortExact.isIso_g_iff hseq).2 hzero
    have hEc := segreOperationTotal_rank_one Y hY E L hE (asIso g) c hc
    rw [segreSeries_rank_zero, one_mul]
    exact congrArg PowerSeries.mk (funext fun j => (hEc j).trans (hLc j).symm)
  | succ r =>
    let iE := etaleMap_carrierMap Y hY.1 E' E hE' hE f
    let qL := etaleMap_carrierMap Y hY.1 E L hE hL g
    have hi : stackFiniteLocallyFree_toEtaleMap iE = f :=
      etaleMap_carrierMap_toEtaleMap Y hY.1 E' E hE' hE f
    have hq : stackFiniteLocallyFree_toEtaleMap qL = g :=
      etaleMap_carrierMap_toEtaleMap Y hY.1 E L hE hL g
    have hex : ∀ (f' : stackFiniteLocallyFree_toEtale E' ⟶ stackFiniteLocallyFree_toEtale E)
        (g' : stackFiniteLocallyFree_toEtale E ⟶ stackFiniteLocallyFree_toEtale L),
        f' = f → g' = g → ∃ w' : f' ≫ g' = 0, (ShortComplex.mk f' g' w').ShortExact := by
      rintro _ _ rfl rfl
      exact ⟨w, hseq⟩
    obtain ⟨w', hseq'⟩ := hex _ _ hi hq
    have hrec : ∀ n, segreOperationTotal Y hY E' (r + 1) hE' (n + 1) =
        segreOperationTotal Y hY E (r + 1 + 1) hE (n + 1) +
          segreOperationTotal Y hY E (r + 1 + 1) hE n * c := fun n => by
      refine LinearMap.ext (directSum_eq_of_lof _ _ fun m γ => ?_)
      rw [LinearMap.add_apply, Module.End.mul_apply, segreOperationTotal_lof,
        segreOperationTotal_lof, hc, segreOperationTotal_lof]
      exact segreOperations_quotientLine_recurrence_lof Y hY E' E L r hE' hE hL iE qL w' hseq' n m γ
    apply PowerSeries.ext
    intro k
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    simp only [PowerSeries.coeff_mk, hLc]
    exact sum_antidiagonal_of_recurrence _ _ c
      ((segreOperationTotal_zero Y hY E _ hE).trans (segreOperationTotal_zero Y hY E' _ hE').symm)
      hrec k

end

end HodgeAtoms.Stack
