module

public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.novikov_connection.parity

public section
namespace HodgeAtoms

/-- A vanishing pullback of an insertion still vanishes when only basis
indices of one parity are retained. -/
theorem bigJFixed_parity_pull
    {Y A : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    [TopologicalSpace A] [MulAction ℂˣ A] [ContinuousSMul ℂˣ A]
    (g : C(A,Y)) (hg : ∀ (t : ℂˣ) (v : A), g (t • v) = t • g v)
    {N : ℕ} (b : Fin N → BorelCohomologyRing Y ℂ) (δ : Fin N → ℕ)
    (hb : ∀ i k, k ≠ δ i → b i k = 0) (c : Fin N → Polynomial ℂ) (d : ℕ) :
    let M := BorelCohomologyRing Y ℂ
    letI : Module (Polynomial ℂ) M := Module.compHom M
      (Polynomial.aeval (R := ℂ) (borelLambda Y ℂ)).toRingHom
    let pull := borelCohomologyRingPullback (R := ℂ) g hg
    pull (∑ j, c j • b j) = 0 →
    pull (∑ j, (if δ j % 2 = d then c j else 0) • b j) = 0 := by
  classical
  intro M
  let : Module (Polynomial ℂ) M := Module.compHom M
    (Polynomial.aeval (R := ℂ) (borelLambda Y ℂ)).toRingHom
  intro pull hz
  have hp (j : Fin N) (k : ℕ) (h : pull (c j • b j) k ≠ 0) : k % 2 = δ j % 2 := by
    have eq : DirectSum.of _ (δ j) (b j (δ j)) = b j := by
      refine DirectSum.ext fun l => ?_
      by_cases hl : l = δ j
      · subst l
        rw [DirectSum.of_eq_same]
      · rw [DirectSum.of_eq_of_ne _ _ _ hl, hb j l hl]
    change pull (Polynomial.aeval (R := ℂ) (borelLambda Y ℂ) (c j) * b j) k ≠ 0 at h
    have he := borelCohomologyRingPullback_apply_of (R := ℂ) g hg (δ j) (b j (δ j))
    simp only [DirectSum.lof_eq_of] at he
    rw [eq] at he
    unfold pull at h
    rw [map_mul, ← Polynomial.aeval_algHom_apply, borelCohomologyRingPullback_lambda, he] at h
    have ho := borelPolynomial_parity A (c j) (δ j) _ k h
    simp only [Nat.odd_iff] at ho
    omega
  refine DirectSum.ext fun k => ?_
  rw [map_sum, DFinsupp.finsetSum_apply]
  by_cases hk : k % 2 = d
  · rw [← hz, map_sum, DFinsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    split
    · rfl
    · rename_i he
      have h : pull (c j • b j) k = 0 := Classical.byContradiction fun hn => he ((hp j k hn).symm.trans hk)
      simp [h]
  · rw [DFinsupp.zero_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    split
    · rename_i he
      exact Classical.byContradiction fun hn => hk ((hp j k hn).trans he)
    · simp

end HodgeAtoms
