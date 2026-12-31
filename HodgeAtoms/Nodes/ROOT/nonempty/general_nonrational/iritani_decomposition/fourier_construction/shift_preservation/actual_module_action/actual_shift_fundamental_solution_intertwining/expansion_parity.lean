module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_ops
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.api

public noncomputable section

open scoped TensorProduct

namespace HodgeAtoms

/-- Acting by degree parity on a localized Borel loop carries an expansion at infinity to the
parity-transformed coefficients. -/
@[blueprint "HodgeAtoms.borelLoopExpansionAtInfinity_parity"]
theorem borelLoopExpansionAtInfinity_parity {Y : Type} [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    {u : LocalizedBorelLoopCohomology Y ℂ} {a : ℤ → BorelCohomologyRing Y ℂ}
    (h : BorelLoopExpansionAtInfinity Y ℂ u a) :
    BorelLoopExpansionAtInfinity Y ℂ (localizedBorelLoopParity Y u)
      (fun i => borelCohomologyParity Y (a i)) := by
  obtain ⟨⟨N, hN⟩, s, p, hs_inj, hu, hconv⟩ :=
    (borelLoopExpansionAtInfinity_iff Y ℂ u a).mp h
  refine (borelLoopExpansionAtInfinity_iff Y ℂ _ _).mpr
    ⟨⟨N, fun i hi => by rw [hN i hi, map_zero]⟩, s, borelLoopParity Y p, hs_inj, ?_, ?_⟩
  · rw [hu, localizedBorelLoopParity_tmul]
  · intro i
    let U : BorelLoopCohomologyRing Y ℂ :=
      (algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ)) s.val
    have hden : ∀ j : ℕ, borelCohomologyParity Y (U.coeff j) = U.coeff j := by
      intro j
      have hcomm := (borelLoopParity Y).commutes s.val
      have hc := congrArg (fun q : BorelLoopCohomologyRing Y ℂ => q.coeff j) hcomm
      rw [borelLoopParity_apply, Polynomial.coeff_map] at hc
      exact hc
    have hsum_par :
        borelCohomologyParity Y (U.sum (fun j c => c * a (i - (j : ℤ)))) =
          U.sum (fun j c => c * borelCohomologyParity Y (a (i - (j : ℤ)))) := by
      rw [borelLoopExpansionAtInfinity_sum_range Y ℂ U a i,
        borelLoopExpansionAtInfinity_sum_range Y ℂ U
          (fun k : ℤ => borelCohomologyParity Y (a k)) i, map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_mul, hden j]
    calc
      U.sum (fun j c => c * borelCohomologyParity Y (a (i - (j : ℤ))))
          = borelCohomologyParity Y (U.sum (fun j c => c * a (i - (j : ℤ)))) :=
            hsum_par.symm
      _ = borelCohomologyParity Y (if 0 ≤ i then p.coeff i.toNat else 0) := by
            rw [hconv i]
      _ = if 0 ≤ i then (borelLoopParity Y p).coeff i.toNat else 0 := by
            by_cases hi : 0 ≤ i
            · rw [ite_eq_left hi, ite_eq_left hi, borelLoopParity_apply,
                Polynomial.coeff_map]
              rfl
            · rw [ite_eq_right hi, ite_eq_right hi, map_zero]

end HodgeAtoms
