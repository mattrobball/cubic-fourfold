module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.SuperMvPowerSeries.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.Order.Antidiag.Finsupp
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.coefficients

public section

namespace HodgeAtoms

open TauCeti

/-- A linear change of the bulk variables respecting parity preserves the odd degree of every
nonzero coefficient of an ordered monomial. -/
theorem orderedMonomial_linear_preserves_oddDegree
    {K : Type} [Fintype K] [LinearOrder K] (p : K → ZMod 2)
    (U : Matrix K K ℂ) (hU : ∀ i j, U i j ≠ 0 → p i = p j)
    (n m : K →₀ ℕ)
    (h : ((((n.support.sort).map fun i =>
        (∑ j, U i j • TauCeti.SuperMvPowerSeries.X p (AlgHom.id ℂ ℂ) j) ^ n i).prod).coeff m) ≠ 0) :
    TauCeti.oddDegree p m = TauCeti.oddDegree p n := by
  classical
  let Xc : K → TauCeti.SuperMvPowerSeries p (AlgHom.id ℂ ℂ) :=
    fun j => TauCeti.SuperMvPowerSeries.X p (AlgHom.id ℂ ℂ) j
  let W : K → TauCeti.SuperMvPowerSeries p (AlgHom.id ℂ ℂ) :=
    fun i => ∑ j, U i j • Xc j
  let P : TauCeti.SuperMvPowerSeries p (AlgHom.id ℂ ℂ) → ℕ → Prop :=
    fun x a => ∀ m : K →₀ ℕ, x.coeff m ≠ 0 → TauCeti.oddDegree p m = a
  have hP_one : P (1 : TauCeti.SuperMvPowerSeries p (AlgHom.id ℂ ℂ)) 0 := by
    intro m hm
    rw [TauCeti.SuperMvPowerSeries.coeff_one] at hm
    have hm0 : m = 0 := by
      by_contra h0
      exact hm (by rw [ite_eq_right h0])
    rw [hm0, map_zero]
  have hP_W : ∀ i, P (W i) (if p i = 1 then 1 else 0) := by
    intro i m hm
    have hcoeff : (∑ j : K, U i j • Xc j).coeff m =
        ∑ j : K, U i j • (Xc j).coeff m := by
      rw [superCoeff_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [TauCeti.SuperMvPowerSeries.coeff_smul]
    change (∑ j : K, U i j • Xc j).coeff m ≠ 0 at hm
    rw [hcoeff] at hm
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    have hUj : U i j ≠ 0 := by
      intro h0
      exact hj (by rw [h0, zero_smul])
    have hXj : (Xc j).coeff m ≠ 0 := by
      intro h0
      exact hj (by rw [h0, smul_zero])
    have hmsingle : m = Finsupp.single j 1 := by
      by_contra hne
      exact hXj (by
        change (TauCeti.SuperMvPowerSeries.X p (AlgHom.id ℂ ℂ) j).coeff m = 0
        rw [TauCeti.SuperMvPowerSeries.coeff_X, ite_eq_right hne])
    rw [hmsingle, TauCeti.oddDegree_single]
    rw [hU i j hUj]
  have hP_mul : ∀ {x y : TauCeti.SuperMvPowerSeries p (AlgHom.id ℂ ℂ)} {a b : ℕ},
      P x a → P y b → P (x * y) (a + b) := by
    intro x y a b hx hy m hm
    have hsf : OddSquarefree p m := by
      by_contra hnot
      exact hm (TauCeti.SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree (x * y) hnot)
    rw [superCoeff_mul x y hsf] at hm
    obtain ⟨q, hq, hq0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    have hprod : x.coeff q.1 * y.coeff q.2 ≠ 0 := by
      intro h0
      exact hq0 (by rw [h0, smul_zero])
    have hxq : x.coeff q.1 ≠ 0 := fun h0 => hprod (by rw [h0, zero_mul])
    have hyq : y.coeff q.2 ≠ 0 := fun h0 => hprod (by rw [h0, mul_zero])
    have hsum : q.1 + q.2 = m := Finset.mem_antidiagonal.mp hq
    rw [← hsum, map_add, hx q.1 hxq, hy q.2 hyq]
  have hP_pow : ∀ (i : K) (k : ℕ),
      P (W i ^ k) (k * (if p i = 1 then 1 else 0)) := by
    intro i k
    induction k with
    | zero =>
      rw [pow_zero, zero_mul]
      exact hP_one
    | succ k ih =>
      rw [pow_succ, Nat.succ_mul]
      exact hP_mul ih (hP_W i)
  have hlist : ∀ l : List K,
      P ((l.map fun i => (W i) ^ n i).prod)
        ((l.map fun i => n i * (if p i = 1 then 1 else 0)).sum) := by
    intro l
    induction l with
    | nil =>
      simpa using hP_one
    | cons i l ih =>
      rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons]
      exact hP_mul (hP_pow i (n i)) ih
  have hdeg := hlist n.support.sort m h
  rw [hdeg, TauCeti.oddDegree_apply]
  have hmap : (n.support.sort.map fun i => n i * (if p i = 1 then 1 else 0)) =
      (n.support.sort.map fun i => if p i = 1 then n i else 0) := by
    refine List.map_congr_left fun i _ => ?_
    by_cases hp : p i = 1 <;> simp [hp]
  rw [hmap]
  rw [← List.sum_toFinset (fun i => if p i = 1 then n i else 0)
    (Finset.sort_nodup n.support (· ≤ ·))]
  rw [Finset.sort_toFinset]
  rfl

end HodgeAtoms
