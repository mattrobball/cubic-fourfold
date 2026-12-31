module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.word_sum
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic

public section
namespace HodgeAtoms.QRR

/-- Split each coefficient into a sum over labels mapping to that letter.
The ordered product needs no commutativity assumption. -/
theorem wordSum_fiber_sum {Λ U S : Type*} [Fintype Λ] [DecidableEq Λ] [Fintype U] [Ring S]
    (dg : Λ → ℤ) (k : ℕ) (f : (Fin k → Λ) → S) (b : U → Λ) (t : U → S) :
    wordSum dg k f (fun j => ∑ u, if b u = j then t u else 0) =
      wordSum (dg ∘ b) k (fun v => f (b ∘ v)) t := by
  classical
  have expand : ∀ (r : ℕ) (g : Fin r → U → S),
      (List.ofFn fun i => ∑ u, g i u).prod =
        ∑ v : Fin r → U, (List.ofFn fun i => g i (v i)).prod := by
    intro r
    induction r with
    | zero => intro g; simp
    | succ r ih =>
      intro g
      rw [List.ofFn_succ, List.prod_cons, ih (fun i => g i.succ), Finset.sum_mul,
        ← (Fin.consEquiv (fun _ : Fin (r+1) => U)).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [List.ofFn_succ, List.prod_cons]
      simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
  rw [wordSum_def, wordSum_def]
  have row (w : Fin k → Λ) :
      wordProd (dg ∘ w) ((fun j => ∑ u, if b u = j then t u else 0) ∘ w) * f w =
      ∑ v : Fin k → U, wordProd (dg ∘ w)
        (fun i => if b (v i) = w i then t (v i) else 0) * f w := by
    simp only [wordProd_def, Function.comp_def]
    rw [expand k (fun i u => if b u = w i then t u else 0), Finset.smul_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl (fun w (_ : w ∈ Finset.univ) => row w), Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_eq_single_of_mem (b ∘ v) (Finset.mem_univ _)]
  · simp only [Function.comp_apply, ite_true]; rfl
  · intro w _ hw
    have h : ∃ i, b (v i) ≠ w i := by
      by_contra! hh
      exact hw (funext fun i => (hh i).symm)
    obtain ⟨i,hi⟩ := h
    rw [wordProd_def, List.prod_eq_zero, smul_zero, zero_mul]
    exact List.mem_ofFn.mpr ⟨i, ite_eq_right hi⟩

end HodgeAtoms.QRR
