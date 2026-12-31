module

public import TauCeti.RingTheory.SuperMvPowerSeries.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Multiset.Sort
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star_blocks
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.product

public section
open scoped Classical
namespace HodgeAtoms
open TauCeti SuperMvPowerSeries

/-- Multiplying the ordered monomials of the successive blocks of a Fourier term
gives the sorting sign of its concatenated word, including when a repeated odd
letter makes both sides zero. -/
theorem superMonomial_prod_bulkKoszulSign
    {L K : Type} [AddCommGroup L] [LinearOrder K] (θ : K → ℤ) (p : K → ZMod 2)
    (hp : ∀ i, Odd (θ i) ↔ p i = 1)
    (blocks : List (L × (K →₀ ℕ))) :
    (blocks.map fun x => monomial p (AlgHom.id ℂ ℂ) x.2 1).prod =
      ((bulkKoszulSign θ (blocks.flatMap fun x => x.2.toMultiset.sort).get : ℤ) : ℂ) •
        monomial p (AlgHom.id ℂ ℂ) (blocks.map Prod.snd).sum 1 := by
  have hc (m n : K →₀ ℕ) : bulkCrossExp θ m n = koszulExponent p m n := by
    rw [bulkCrossExp_def, koszulExponent_apply]
    simp only [Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [hp, mul_comm (m i), ite_mul, zero_mul, and_comm, and_left_comm]
  let X (x : L × (K →₀ ℕ)) := monomial p (AlgHom.id ℂ ℂ) x.2 1
  have hmul (x y : L × (K →₀ ℕ)) :
      X x * X y = (bulkProdSign θ x y : ℂ) • X (x + y) := by
    have hu (u : ℤˣ) (a : SuperMvPowerSeries p (AlgHom.id ℂ ℂ)) :
        u • a = (u.val : ℂ) • a := by
      rcases Int.units_eq_one_or u with rfl | rfl <;> simp
    unfold X
    rw [monomial_mul_monomial, hu, map_one, one_mul, bulkProdSign_eq, hc]
    simp
  cases blocks with
  | nil =>
      have hz := bulkKoszulSign_sort_get θ (0 : K →₀ ℕ)
      rw [Finsupp.toMultiset_zero, Multiset.sort_zero] at hz
      rw [List.map_nil, List.prod_nil, List.flatMap_nil, hz, Int.cast_one, one_smul,
        List.map_nil, List.sum_nil]
      rfl
  | cons x xs =>
    induction xs generalizing x with
    | nil =>
        rw [List.map_singleton, List.prod_singleton, List.flatMap_singleton,
          bulkKoszulSign_sort_get, Int.cast_one, one_smul, List.map_singleton, List.sum_singleton]
    | cons y ys ih =>
        change (X x :: X y :: ys.map X).prod = _
        rw [List.prod_cons, List.prod_cons, ← mul_assoc, hmul, smul_mul_assoc]
        have h := ih (x + y)
        rw [List.map_cons, List.prod_cons] at h
        change X (x + y) * (ys.map X).prod = _ at h
        rw [h, smul_smul, mul_comm, bulkKoszulSign_merge]
        simp only [List.map_cons, List.sum_cons, Prod.snd_add, add_assoc]

end HodgeAtoms
