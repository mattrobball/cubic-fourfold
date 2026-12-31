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

public section

namespace HodgeAtoms
open TauCeti SuperMvPowerSeries

/-- A finite linear combination of pairs of ordered monomials has the
coefficient rule for a change of coordinates. The two entries use the
original and transformed variables respectively. -/
theorem coeff_of_mem_sortedProd_pair_span
    {K : Type} [Fintype K] [LinearOrder K] (p : K → ZMod 2)
    (U : Matrix K K ℂ)
    (f : SuperMvPowerSeries p (AlgHom.id ℂ ℂ) × SuperMvPowerSeries p (AlgHom.id ℂ ℂ))
    (m : K →₀ ℕ) :
    let Y := fun i => ∑ j, U i j • X p (AlgHom.id ℂ ℂ) j
    let V := fun i => (X p (AlgHom.id ℂ ℂ) i, Y i)
    let M := Submodule.span ℂ (Set.range (fun n : K →₀ ℕ =>
      (n.support.sort.map fun i => V i ^ n i).prod))
    (∀ i, p i = 1 → Y i * Y i = 0) → f ∈ M →
    f.2.coeff m = ∑ n ∈ Finset.finsuppAntidiag (Finset.univ : Finset K) m.degree,
      ((n.support.sort.map fun i => Y i ^ n i).prod).coeff m * f.1.coeff n := by
  classical
  intro Y V M hsq hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨r, rfl⟩ := hx
    have hp (s : List K) :
        (s.map (fun i => V i ^ r i)).prod =
        ((s.map fun i => (X p (AlgHom.id ℂ ℂ) i) ^ r i).prod,
          (s.map fun i => Y i ^ r i).prod) := by
      induction s with
      | nil => rfl
      | cons i s ih =>
        rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]; rfl
    dsimp only
    rw [hp, sortedProd_X]
    by_cases hr : OddSquarefree p r
    · rw [Finset.sum_eq_single r]
      · rw [coeff_monomial_same hr, mul_one]
      · intro n _ hn
        rw [coeff_monomial_ne hn, mul_zero]
      · intro h
        have hd : m.degree ≠ r.degree :=
          fun e => h (Finset.mem_finsuppAntidiag'.mpr ⟨e.symm, Finset.subset_univ _⟩)
        rw [orderedMonomial_linear_X_coeff_eq_zero_of_degree_ne p U r m hd, zero_mul]
    · rw [monomial_eq_zero_of_not_oddSquarefree hr, sortedProd_eq_zero_of_not_oddSquarefree hsq r hr]
      simp only [coeff_zero, mul_zero, Finset.sum_const_zero]
  | zero =>
    simp only [Prod.fst_zero, Prod.snd_zero, coeff_zero, mul_zero, Finset.sum_const_zero]
  | add x y _ _ hx hy =>
    simp only [Prod.fst_add, Prod.snd_add, coeff_add, hx, hy, mul_add, Finset.sum_add_distrib]
  | smul c x _ hx =>
    change (c • x.2).coeff m = ∑ n ∈ Finset.finsuppAntidiag (Finset.univ : Finset K) m.degree,
      ((n.support.sort.map fun i => Y i ^ n i).prod).coeff m * (c • x.1).coeff n
    simp only [coeff_smul, smul_eq_mul, hx, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => mul_left_comm _ _ _

end HodgeAtoms
