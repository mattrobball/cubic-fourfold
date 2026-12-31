module

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Fin

public section

open scoped BigOperators

namespace HodgeAtoms.QRR

/-- A sum over exponent vectors with entries below `B`. -/
theorem sum_piFinset_range {M : Type*} [AddCommMonoid M] (m B : ℕ) (g : (Fin m → ℕ) → M) :
    ∑ k ∈ Fintype.piFinset (fun _ : Fin m => Finset.range B), g k =
      ∑ k : Fin m → Fin B, g fun j => (k j : ℕ) := by
  symm
  refine Finset.sum_bij (fun k _ j => (k j : ℕ)) (fun k _ => ?_) (fun k _ k' _ h => ?_)
    (fun k hk => ?_) fun _ _ => rfl
  · exact Fintype.mem_piFinset.mpr fun j => Finset.mem_range.mpr (k j).2
  · exact funext fun j => Fin.ext (congrFun h j)
  · exact ⟨fun j => ⟨k j, Finset.mem_range.mp (Fintype.mem_piFinset.mp hk j)⟩, Finset.mem_univ _, rfl⟩

/-- A sum over words in a product. -/
theorem sum_word_prod {M α β : Type*} [AddCommMonoid M] [Fintype α] [Fintype β] (m : ℕ)
    (g : (Fin m → α × β) → M) :
    ∑ w, g w = ∑ k : Fin m → α, ∑ u : Fin m → β, g fun j => (k j, u j) := by
  let e : (Fin m → α × β) ≃ (Fin m → α) × (Fin m → β) :=
    ⟨fun w => (fun j => (w j).1, fun j => (w j).2), fun p j => (p.1 j, p.2 j), fun _ => rfl,
      fun _ => rfl⟩
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  rfl

/-- The order of summation in the series of a J-function: words, classes and dual classes. -/
theorem sum_word_exchange {S K U I Γ : Type*} [Ring S] [Algebra ℂ S] [Fintype K] [Fintype U]
    [Fintype I] (Dn : Finset Γ) (c : ℂ) (W : K → U → S) (Q : Γ → S) (T : Γ → K → U → I → S) :
    ∑ d ∈ Dn, ∑ k, ∑ i, c • ∑ u, W k u * (Q d * T d k u i) =
      c • ∑ k, ∑ u, W k u * ∑ d ∈ Dn, Q d * ∑ i, T d k u i := by
  simp only [Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun k _ => ?_)
  exact (Finset.sum_congr rfl fun d _ => Finset.sum_comm).trans Finset.sum_comm

end HodgeAtoms.QRR
