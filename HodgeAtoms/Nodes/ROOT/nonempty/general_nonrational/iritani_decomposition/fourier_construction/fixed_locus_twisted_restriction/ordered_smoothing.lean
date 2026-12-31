module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_euler
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators

public section
namespace HodgeAtoms

/-- Pair the ordered inverse smoothing factors with any additive test. Each
attachment gets its own truncation bound. No Euler operator is moved past a
cotangent operator on a different branch. -/
theorem bigJFixed_ordered_smoothing {R D : Type*} [Ring R] [AddCommMonoid D] {n : ℕ}
    (E ψ : Fin n → R) (u : Fin n → Rˣ) (m : Fin n → ℕ)
    (hn : ∀ i, ψ i ^ m i = 0) (hc : ∀ i, Commute (ψ i) (u i : R))
    (d : Fin n → Rˣ) (hd : ∀ i, (d i : R) = -ψ i - (u i : R)) (P : R →+ D) :
    P (List.ofFn fun i => E i * (↑((d i)⁻¹) : R)).prod =
      ∑ k : ∀ i, Fin (m i), P (List.ofFn fun i => E i *
        (-((-ψ i) ^ (k i).val * (↑(u i ^ (-((k i).val : ℤ) - 1)) : R)))).prod := by
  classical
  have expand {r : ℕ} (b : Fin r → ℕ) (f : ∀ i, Fin (b i) → R) :
      (List.ofFn fun i => ∑ j, f i j).prod =
        ∑ k : ∀ i, Fin (b i), (List.ofFn fun i => f i (k i)).prod := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [List.ofFn_succ, List.prod_cons, ih (fun i => b i.succ) (fun i => f i.succ),
        ← (Fin.consEquiv fun i => Fin (b i)).sum_comp, Fintype.sum_prod_type, Finset.sum_mul_sum]
      simp only [Fin.consEquiv_apply, List.ofFn_succ, List.prod_cons, Fin.cons_zero, Fin.cons_succ]
  obtain ⟨d',hd',he⟩ := bigJFixed_node_euler E ψ u m hn hc
  have dd : d = d' := funext fun i => Units.ext ((hd i).trans (hd' i).symm)
  rw [dd, he, ← map_sum, ← expand m (fun i j => E i *
    (-((-ψ i) ^ j.val * (↑(u i ^ (-(j.val : ℤ) - 1)) : R))))]
  congr 3
  funext i
  rw [← Finset.mul_sum, Finset.sum_neg_distrib, ← Fin.sum_univ_eq_sum_range]

end HodgeAtoms
