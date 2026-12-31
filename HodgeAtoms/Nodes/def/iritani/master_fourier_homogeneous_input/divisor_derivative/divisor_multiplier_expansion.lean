module

public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.api
public import HodgeAtoms.Nodes.def.iritani.master_normal_chern_factors_public.localizedZ.api
public import HodgeAtoms.Nodes.def.iritani.master_fourier_homogeneous_input.divisor_derivative.borel_loop_C_mul

public section

open scoped TensorProduct DirectSum

namespace HodgeAtoms

/-- Multiplying a loop expansion at infinity by the divisor multiplier
`c • z + ξW` shifts the expansion by one for the `z` part and multiplies it by the
degree-two Borel class for the constant part. -/
theorem borelLoopExpansionAtInfinity_divisor_multiplier
    (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (c : ℂ) (ξ : borelCohomology (ModuleCat.of ℂ ℂ) Y 2)
    {v : LocalizedBorelLoopCohomology Y ℂ}
    {a : ℤ → BorelCohomologyRing Y ℂ}
    (h : BorelLoopExpansionAtInfinity Y ℂ v a) :
    BorelLoopExpansionAtInfinity Y ℂ
      ((c • localizedZ Y +
          (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
            (Polynomial.C
              (DirectSum.of (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) 2 ξ) :
                BorelLoopCohomologyRing Y ℂ)) * v)
      (fun i => c • a (i - 1) +
        DirectSum.of (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) 2 ξ * a i) := by
  let ξH := DirectSum.of (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) 2 ξ
  have hz : BorelLoopExpansionAtInfinity Y ℂ (localizedZ Y * v)
      (fun i => a (i - 1)) := by
    rw [localizedZ_def]
    exact borelLoopExpansionAtInfinity_z_mul Y ℂ h
  have hc : BorelLoopExpansionAtInfinity Y ℂ (c • (localizedZ Y * v))
      (fun i => c • a (i - 1)) :=
    borelLoopExpansionAtInfinity_smul Y ℂ c hz
  have hξ : BorelLoopExpansionAtInfinity Y ℂ
      (((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
        (Polynomial.C ξH : BorelLoopCohomologyRing Y ℂ)) * v)
      (fun i => ξH * a i) := by
    have hcc := borelLoopExpansionAtInfinity_C_mul Y ξH h
    rwa [borelLoopToRational_apply] at hcc
  have hsum := borelLoopExpansionAtInfinity_add Y ℂ hc hξ
  have heq : (c • localizedZ Y +
      (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
        (Polynomial.C ξH : BorelLoopCohomologyRing Y ℂ)) * v =
      c • (localizedZ Y * v) +
        ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
          (Polynomial.C ξH : BorelLoopCohomologyRing Y ℂ)) * v := by
    rw [add_mul, smul_mul_assoc]
  rw [heq]
  exact hsum

end HodgeAtoms
