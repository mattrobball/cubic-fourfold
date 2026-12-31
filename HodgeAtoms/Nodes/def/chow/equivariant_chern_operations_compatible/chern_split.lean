module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks
public import Mathlib.RingTheory.PowerSeries.Basic
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_unit
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map.additive.api
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.chern_operation_total_zero
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_vanishing_trivial_unit_chern
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible.split_modules

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

variable {K : Type u} [Field K] (Y : StackOver (Spec (CommRingCat.of K)))
  (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
    dmFiniteTypeProperStacks.IsFiniteTypeStack Y)

/-- The total Chern class of a module of constant rank, as a power series of operations. -/
@[blueprint "chern_total_series"]
def chernTotalSeries (F : StackFiniteLocallyFreeModule Y.X) (r : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = r) :
    PowerSeries (Module.End ℚ (DirectSum ℤ fun m => rationalChowGroup Y.X m)) :=
  PowerSeries.mk (chernOperationTotal Y hY F r hF)

variable {Y hY}

/-- Modules with the same total Chern class have the same Chern operations. -/
@[blueprint "chern_total_series_operations"]
theorem chernOperationsDMStacks_eq_of_chernTotalSeries_eq
    (F G : StackFiniteLocallyFreeModule Y.X) (r s : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = r)
    (hG : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (G.pullback x).rank t = s)
    (h : chernTotalSeries Y hY F r hF = chernTotalSeries Y hY G s hG) (j : ℕ) (m : ℤ) :
    chernOperationsDMStacks Y hY F r hF j m = chernOperationsDMStacks Y hY G s hG j m := by
  have hj := congrArg (PowerSeries.coeff j) h
  simp only [chernTotalSeries, PowerSeries.coeff_mk] at hj
  apply LinearMap.ext
  intro γ
  have := congrArg (fun q => q (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m γ)) hj
  simp only [chernOperationTotal_lof] at this
  exact DirectSum.of_injective (β := fun d => rationalChowGroup Y.X d) (m - (j : ℤ)) this

/-- The Whitney formula for a split extension of Cartesian modules. -/
@[blueprint "chern_total_series_split"]
theorem chernTotalSeries_split
    (N E G : StackFiniteLocallyFreeModule Y.X) (rN rE rG : ℕ)
    (hN : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (N.pullback x).rank t = rN)
    (hE : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (E.pullback x).rank t = rE)
    (hG : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (G.pullback x).rank t = rG)
    (i : N.carrier ⟶ E.carrier) (q : E.carrier ⟶ G.carrier)
    (r : E.carrier ⟶ N.carrier) (s : G.carrier ⟶ E.carrier)
    (h1 : i ≫ r = 𝟙 N.carrier) (h2 : s ≫ q = 𝟙 G.carrier) (h3 : i ≫ q = 0)
    (h4 : r ≫ i + q ≫ s = 𝟙 E.carrier) :
    chernTotalSeries Y hY E rE hE =
      chernTotalSeries Y hY N rN hN * chernTotalSeries Y hY G rG hG := by
  have w : stackFiniteLocallyFree_toEtaleMap i ≫ stackFiniteLocallyFree_toEtaleMap q = 0 := by
    rw [← stackFiniteLocallyFree_toEtaleMap_comp, h3, stackFiniteLocallyFree_toEtaleMap_zero]
  have split : (ShortComplex.mk _ _ w).Splitting :=
    { r := stackFiniteLocallyFree_toEtaleMap r
      s := stackFiniteLocallyFree_toEtaleMap s
      f_r := by
        change stackFiniteLocallyFree_toEtaleMap i ≫ stackFiniteLocallyFree_toEtaleMap r = 𝟙 _
        rw [← stackFiniteLocallyFree_toEtaleMap_comp, h1, stackFiniteLocallyFree_toEtaleMap_id]
      s_g := by
        change stackFiniteLocallyFree_toEtaleMap s ≫ stackFiniteLocallyFree_toEtaleMap q = 𝟙 _
        rw [← stackFiniteLocallyFree_toEtaleMap_comp, h2, stackFiniteLocallyFree_toEtaleMap_id]
      id := by
        change stackFiniteLocallyFree_toEtaleMap r ≫ stackFiniteLocallyFree_toEtaleMap i +
          stackFiniteLocallyFree_toEtaleMap q ≫ stackFiniteLocallyFree_toEtaleMap s = 𝟙 _
        rw [← stackFiniteLocallyFree_toEtaleMap_comp, ← stackFiniteLocallyFree_toEtaleMap_comp,
          ← stackFiniteLocallyFree_toEtaleMap_add, h4, stackFiniteLocallyFree_toEtaleMap_id] }
  have hw := (((chernOperations_whitney Y hY).2 N E G rN rE rG hN hE hG _ _ w
    split.shortExact).1)
  ext k : 1
  rw [PowerSeries.coeff_mul]
  simp only [chernTotalSeries, PowerSeries.coeff_mk]
  exact hw k

/-- A module of rank zero has trivial total Chern class. -/
@[blueprint "chern_total_series_rank_zero"]
theorem chernTotalSeries_eq_one_of_rank_zero (F : StackFiniteLocallyFreeModule Y.X) (r : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = r)
    (h0 : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = 0) :
    chernTotalSeries Y hY F r hF = 1 := by
  have hid := stackFiniteLocallyFree_id_eq_zero_of_rank_zero F h0
  have h := chernTotalSeries_split (hY := hY) F F F r r r hF hF hF 0 0 0 0
    (by rw [hid, comp_zero]) (by rw [hid, comp_zero]) (by rw [comp_zero])
    (by rw [hid, comp_zero, add_zero])
  have hc0 : chernOperationTotal Y hY F r hF 0 = 1 :=
    chernOperationTotal_zero_dm_stacks Y hY F r hF
  have hmul : ∀ k, chernOperationTotal Y hY F r hF k =
      ∑ p ∈ Finset.antidiagonal k,
        chernOperationTotal Y hY F r hF p.1 * chernOperationTotal Y hY F r hF p.2 := by
    intro k
    have hk := congrArg (PowerSeries.coeff k) h
    rw [PowerSeries.coeff_mul] at hk
    simpa only [chernTotalSeries, PowerSeries.coeff_mk] using hk
  have hvan : ∀ k, k ≠ 0 → chernOperationTotal Y hY F r hF k = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      have hne : ((0, k) : ℕ × ℕ) ≠ (k, 0) := fun e => hk (congrArg Prod.snd e)
      have hsum := Finset.sum_eq_add (s := Finset.antidiagonal k)
        (f := fun p => chernOperationTotal Y hY F r hF p.1 * chernOperationTotal Y hY F r hF p.2)
        (0, k) (k, 0) hne
        (fun p hp hp' => by
          rw [Finset.mem_antidiagonal] at hp
          have h1 : p.1 ≠ 0 := fun e => hp'.1 (Prod.ext e (by simp only; omega))
          have h2 : p.2 ≠ 0 := fun e => hp'.2 (Prod.ext (by simp only; omega) e)
          rw [ih p.1 (by omega) h1, zero_mul])
        (fun hn => absurd (Finset.mem_antidiagonal.mpr (zero_add k)) hn)
        (fun hn => absurd (Finset.mem_antidiagonal.mpr (add_zero k)) hn)
      have h2 := (hmul k).trans hsum
      simp only [hc0, one_mul, mul_one] at h2
      refine LinearMap.ext fun x => DFinsupp.ext fun d => ?_
      have h3 := congrArg (fun y : DirectSum ℤ (fun m => rationalChowGroup Y.X m) => y d)
        (LinearMap.congr_fun h2 x)
      simp only [LinearMap.add_apply, DirectSum.add_apply] at h3
      exact left_eq_add.mp h3
  ext k : 1
  simp only [chernTotalSeries, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  split
  · next hk =>
    subst hk
    exact hc0
  · next hk => exact hvan k hk

/-- Isomorphic modules have the same total Chern class. -/
@[blueprint "chern_total_series_iso"]
theorem chernTotalSeries_congr_iso (F G : StackFiniteLocallyFreeModule Y.X) (r s : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = r)
    (hG : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (G.pullback x).rank t = s)
    (e : F.carrier ≅ G.carrier) :
    chernTotalSeries Y hY F r hF = chernTotalSeries Y hY G s hG := by
  have h0 : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      ((stackFiniteLocallyFree_zero Y.X).pullback x).rank t = 0 := fun x =>
    (FiniteLocallyFreeSheaf.isZero_obj_iff_forall_rank_eq_zero _).mp
      (stackFiniteLocallyFree_zero_pullback_obj_isZero x)
  have hid := stackFiniteLocallyFree_id_eq_zero_of_rank_zero _ h0
  have h := chernTotalSeries_split (hY := hY) (stackFiniteLocallyFree_zero Y.X) F G 0 r s h0 hF hG
    0 e.hom 0 e.inv (by rw [hid, comp_zero]) e.inv_hom_id (by rw [zero_comp])
    (by rw [zero_comp, zero_add, e.hom_inv_id])
  rw [h, chernTotalSeries_eq_one_of_rank_zero _ 0 h0 h0, one_mul]

/-- A module isomorphic to the trivial rank-one module has trivial total Chern class. -/
@[blueprint "chern_total_series_unit"]
theorem chernTotalSeries_eq_one_of_iso_unit (F : StackFiniteLocallyFreeModule Y.X) (r : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = r)
    (e : F.carrier ≅ (stackFiniteLocallyFree_unit Y.X).carrier) :
    chernTotalSeries Y hY F r hF = 1 := by
  have hU : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      ((stackFiniteLocallyFree_unit Y.X).pullback x).rank t = 1 :=
    stackFiniteLocallyFree_unit_rank Y.X
  rw [chernTotalSeries_congr_iso F _ r 1 hF hU e]
  ext k : 1
  simp only [chernTotalSeries, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  split
  · next hk =>
    subst hk
    exact chernOperationTotal_zero_dm_stacks Y hY _ 1 hU
  · next hk =>
    apply DirectSum.linearMap_ext
    intro m
    apply LinearMap.ext
    intro γ
    simp only [LinearMap.comp_apply, chernOperationTotal_lof, LinearMap.zero_apply,
      LinearMap.zero_comp]
    rw [(chernVanishingTrivialUnitChern Y hY hU).2 k m γ (Nat.one_le_iff_ne_zero.mpr hk),
      map_zero]

end HodgeAtoms.Stack
