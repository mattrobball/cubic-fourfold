module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_smoothing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Finprod

public section
namespace HodgeAtoms

/-- Distribute a test across the ordered flags, allowing a different finite
set of powers at each flag, including a singleton at a free marking. -/
theorem bigJFixed_flag_sum {R D : Type*} [Ring R] [AddCommMonoid D] {n : ℕ}
    (s : Fin n → Finset ℕ) (f : Fin n → ℕ → R) (hf : ∀ i k, k ∉ s i → f i k = 0)
    (P : R →+ D) :
    P (List.ofFn fun i => ∑ j ∈ s i, f i j).prod =
      ∑ᶠ t : Fin n → ℕ, P (List.ofFn fun i => f i (t i)).prod := by
  classical
  have expand {r : ℕ} (b : Fin r → Finset ℕ) (g : Fin r → ℕ → R) :
      (List.ofFn fun i => ∑ j ∈ b i, g i j).prod =
        ∑ k : ∀ i, ↥(b i), (List.ofFn fun i => g i (k i)).prod := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [List.ofFn_succ, List.prod_cons, ih (fun i => b i.succ) (fun i => g i.succ),
        ← (Fin.consEquiv fun i => ↥(b i)).sum_comp, Fintype.sum_prod_type,
        ← Finset.sum_coe_sort (b 0) (g 0), Finset.sum_mul_sum]
      simp only [Fin.consEquiv_apply, List.ofFn_succ, List.prod_cons, Fin.cons_zero, Fin.cons_succ]
  rw [expand s f, map_sum, finsum_eq_sum_of_support_subset _ (s := Fintype.piFinset s)]
  · refine Finset.sum_bij (fun k _ i => (k i).val) (fun k _ =>
      Fintype.mem_piFinset.mpr fun i => (k i).property) ?_ ?_ (fun _ _ => rfl)
    · exact fun _ _ _ _ h => funext fun i => Subtype.ext (congrFun h i)
    · exact fun t ht => ⟨fun i => ⟨t i, Fintype.mem_piFinset.mp ht i⟩, Finset.mem_univ _, rfl⟩
  · intro t ht
    refine Fintype.mem_piFinset.mpr fun i => ?_
    by_contra hi
    exact ht ((congrArg P (List.prod_eq_zero (List.mem_ofFn.mpr ⟨i, hf i (t i) hi⟩))).trans
      (map_zero P))

end HodgeAtoms
