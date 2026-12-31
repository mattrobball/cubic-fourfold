module

public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import TauCeti.RingTheory.SuperMvPowerSeries.Basic
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.sorted_products
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_series_linear_subst.monomial_linear_expand
import Mathlib.Algebra.Module.BigOperators

public section
namespace HodgeAtoms
open TauCeti SuperMvPowerSeries

/-- Two homogeneous parts related by the linear coefficient formula lie in the
span of the paired ordered monomials. -/
theorem homogeneous_pair_mem_sortedProd_span
    {K : Type} [Fintype K] [LinearOrder K] (p : K → ZMod 2) (U : Matrix K K ℂ)
    (a b : (K →₀ ℕ) → ℂ) (d : ℕ) :
    let s := Finset.finsuppAntidiag (Finset.univ : Finset K) d
    let x := X p (AlgHom.id ℂ ℂ)
    let Y := fun i => ∑ j, U i j • x j
    let V := fun i => (x i, Y i)
    let M := Submodule.span ℂ (Set.range (fun n : K →₀ ℕ =>
      (n.support.sort.map fun i => V i ^ n i).prod))
    (∀ m ∈ s, b m = ∑ n ∈ s, ((n.support.sort.map fun i => Y i ^ n i).prod).coeff m * a n) →
    ((∑ m ∈ s, a m • monomial p (AlgHom.id ℂ ℂ) m 1),
      (∑ m ∈ s, b m • monomial p (AlgHom.id ℂ ℂ) m 1)) ∈ M := by
  classical
  intro s x Y V M h
  let Z := fun m => monomial p (AlgHom.id ℂ ℂ) m 1
  let T := fun n : K →₀ ℕ => (n.support.sort.map fun i => Y i ^ n i).prod
  have hx (i j : K) : x i * x j =
      (if p i = 1 ∧ p j = 1 then (-1 : ℂ) else 1) • (x j * x i) := by
    rw [X_mul_X]
    have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases h01 (p i) with hi | hi <;> rcases h01 (p j) with hj | hj <;> simp [x, hi, hj]
  have ht (n : K →₀ ℕ) (hn : n ∈ s) :
      T n = ∑ m ∈ s, (T n).coeff m • Z m := by
    have hd : n.degree = d := (Finset.mem_finsuppAntidiag'.mp hn).1
    have he := orderedMonomial_linear_expand p x hx (fun _ hi => X_mul_self hi) U n
    rw [hd] at he
    simp_rw [show ∀ m : K →₀ ℕ, (m.support.sort.map fun j => x j ^ m j).prod = Z m
      from fun m => sortedProd_X p m] at he
    exact he
  have hh : (∑ m ∈ s, b m • Z m) = ∑ n ∈ s, a n • T n := by
    calc
      _ = ∑ m ∈ s, ∑ n ∈ s, ((T n).coeff m * a n) • Z m := by
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [h m hm, Finset.sum_smul]
      _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n hn => ?_
        conv => rhs; rw [ht n hn, Finset.smul_sum]
        exact Finset.sum_congr rfl fun m _ => by rw [smul_smul, mul_comm]
  change (∑ m ∈ s, a m • Z m, ∑ m ∈ s, b m • Z m) ∈ M
  rw [hh]
  have he (s : Finset (K →₀ ℕ)) : (∑ m ∈ s, a m • Z m, ∑ n ∈ s, a n • T n) =
      ∑ n ∈ s, a n • (Z n, T n) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
      rfl
  rw [he]
  refine M.sum_mem fun n _ => M.smul_mem _ ?_
  refine Submodule.subset_span ⟨n, ?_⟩
  have hp (l : List K) : (l.map fun i => V i ^ n i).prod =
      ((l.map fun i => x i ^ n i).prod, (l.map fun i => Y i ^ n i).prod) := by
    induction l with
    | nil => rfl
    | cons i l ih => rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]; rfl
  change (n.support.sort.map fun i => V i ^ n i).prod = (Z n, T n)
  rw [hp, sortedProd_X]

end HodgeAtoms
