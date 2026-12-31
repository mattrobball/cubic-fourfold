module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators

public section
namespace HodgeAtoms
open scoped Classical

/-- Distribute the component choices only at the occupied slots. The
complement of the embedding keeps its prescribed free insertions. -/
theorem bigJFixed_occupied_product {R U B : Type*} [CommSemiring R] [Fintype U] [Fintype B]
    {s n : ℕ} (u : Fin n ↪ Fin s) {A : Fin n → Type*} [∀ j, Fintype (A j)]
    (L : Fin s → U → R) (P : ∀ j, A j → U → R) (last : U → R)
    (Z : B → U → R) (C : U → R)
    (hL : ∀ j v, L (u j) v = ∑ a, P j a v) (hC : ∀ v, C v = ∑ b, Z b v) :
    (∑ x : B × (∀ j, A j), ∑ v, (∏ j, P j (x.2 j) v) *
      (∏ i ∈ (Finset.univ.map u)ᶜ, L i v) * last v * Z x.1 v) =
      ∑ v, (∏ i, L i v) * last v * C v := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.prod_mul_prod_compl (Finset.univ.map u), Finset.prod_map, Fintype.sum_prod_type]
  simp only [hL, hC, Fintype.prod_sum, Finset.mul_sum, Finset.sum_mul]

/-- Reassemble a finite family of ordered evaluations. Each tuple may use
its own finite sets of smoothing powers, including singletons at free slots. -/
theorem bigJFixed_occupied_finsum {R U B : Type*} [CommSemiring R] [Fintype U] [Fintype B]
    {s n : ℕ} (u : Fin n ↪ Fin s) {A : Fin n → Type*} [∀ j, Fintype (A j)]
    (L : (Fin s → ℕ) → Fin s → U → R) (P : (Fin s → ℕ) → ∀ j, A j → U → R)
    (last : U → R) (Z : (Fin s → ℕ) → B → U → R) (C : (Fin s → ℕ) → U → R)
    (hL : ∀ t j v, L t (u j) v = ∑ a, P t j a v) (hC : ∀ t v, C t v = ∑ b, Z t b v)
    {M : Type*} [AddCommMonoid M] (sign : R →+ M)
    (ev : (B × (∀ j, A j)) → (Fin s → ℕ) → M)
    (bound : ∀ x, ∃ S : Fin s → Finset ℕ, ∀ t, ev x t ≠ 0 → ∀ i, t i ∈ S i)
    (eval : ∀ x t, ev x t = sign (∑ v, (∏ j, P t j (x.2 j) v) *
      (∏ i ∈ (Finset.univ.map u)ᶜ, L t i v) * last v * Z t x.1 v)) :
    (∑ x, ∑ᶠ t, ev x t) = ∑ᶠ t, sign (∑ v, (∏ i, L t i v) * last v * C t v) := by
  have fin (x) : Function.HasFiniteSupport (ev x) := by
    obtain ⟨S,hS⟩ := bound x
    exact (Fintype.piFinset S).finite_toSet.subset fun t ht =>
      Fintype.mem_piFinset.mpr (hS t ht)
  rw [sum_finsum_comm Finset.univ ev (fun x _ => fin x)]
  refine congrArg finsum (funext fun t => ?_)
  rw [← bigJFixed_occupied_product u (L t) (P t) last (Z t) (C t) (hL t) (hC t), map_sum]
  exact Finset.sum_congr rfl fun x _ => eval x t

end HodgeAtoms
