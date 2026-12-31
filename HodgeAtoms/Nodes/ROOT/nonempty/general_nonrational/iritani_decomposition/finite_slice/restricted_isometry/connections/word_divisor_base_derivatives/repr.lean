module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.DFinsupp.BigOperators
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.euler_part.betti_round_trip

public section

open scoped DirectSum BigOperators

namespace HodgeAtoms

set_option autoImplicit false

/-- In a homogeneous basis, a vector in one component has no repr coefficients
outside that component's degree. -/
theorem basis_repr_eq_zero_of_homogeneous {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : ℕ → Type*} [∀ n, AddCommMonoid (β n)] [∀ n, Module ℂ (β n)]
    (b : Module.Basis ι ℂ (⨁ n, β n)) (deg : ι → ℕ)
    (hb : ∀ j, ∃ a, b j = DirectSum.of _ (deg j) a)
    {d : ℕ} {x : ⨁ n, β n} (hx : ∃ w, x = DirectSum.of _ d w)
    (i : ι) (hi : deg i ≠ d) : b.repr x i = 0 := by
  obtain ⟨w, hw⟩ := hx
  choose a ha using hb
  have hyx : (∑ j ∈ Finset.univ.filter (fun j => deg j = d), b.repr x j • b j) = x := by
    rw [DirectSum.ext_iff]
    intro n
    by_cases hn : n = d
    · subst hn
      rw [DFinsupp.finsetSum_apply]
      have h2 : x n = ∑ j, (b.repr x j • b j) n := by
        conv_lhs => rw [← b.sum_repr x]
        rw [DFinsupp.finsetSum_apply]
      rw [h2]
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro j _ hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [DFinsupp.smul_apply, ha j, DirectSum.of_apply, dif_neg hj, smul_zero]
    · rw [DFinsupp.finsetSum_apply]
      have hz1 : (∑ j ∈ Finset.univ.filter (fun j => deg j = d),
          (b.repr x j • b j) n) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rw [DFinsupp.smul_apply, ha j, DirectSum.of_apply,
          dif_neg (fun h => hn (h.symm.trans hj)), smul_zero]
      rw [hz1, hw, DirectSum.of_apply, dif_neg (fun h => hn h.symm)]
  rw [← hyx, map_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  have hji : j ≠ i := fun h => hi (h ▸ hj)
  rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
    if_neg hji, smul_zero]

/-- A direct sum of linear equivalences, inverted, acts on a homogeneous element
in its own component. -/
theorem congrLinearEquiv_symm_of {R : Type*} [Semiring R] {ι : Type*} [DecidableEq ι]
    {M : ι → Type*} {N : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]
    (F : ∀ i, M i ≃ₗ[R] N i) (i : ι) (y : N i) :
    (DirectSum.congrLinearEquiv F).symm (DirectSum.of N i y) =
      DirectSum.of M i ((F i).symm y) := by
  rw [LinearEquiv.symm_apply_eq, congrLinearEquiv_of, LinearEquiv.apply_symm_apply]

end HodgeAtoms
