module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.lambda_phase
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_phase
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_amplitude

public section

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index

/-- The Laurent scalars `λ_j` and `q_j` for Fourier branch `j` in a supplied Laurent completion,
using the ramification index for codimension `r`. -/
@[blueprint "fourier_initial_scalars"]
noncomputable def fourierInitialScalars (r j : ℕ) (hr : 2 ≤ r)
    {degA : ℤ} (L : LaurentGradedCompletionData ℂ 2 degA) :
    L.carrier × L.carrier :=
  letI := L.commRing
  letI := L.algebra
  let ι := L.presentation.polynomialMap
  let s : ℤ := ramificationIndex (r : ℤ) (Int.ofNat_le.mpr hr)
  (ι (algebraMap ℂ _ (lambdaPhase r j) * LaurentPolynomial.T (-(s / ((r : ℤ) - 1)))),
    ι (algebraMap ℂ _ (Complex.ofReal (qAmplitude r) * qPhase r j) *
      LaurentPolynomial.T (((r : ℤ) * s) / (2 * ((r : ℤ) - 1)))))

/-- The two Fourier scalars are the images of the ramified Laurent monomials. -/
theorem fourierInitialScalars_def (r j : ℕ) (hr : 2 ≤ r)
    {degA : ℤ} (L : LaurentGradedCompletionData ℂ 2 degA) :
    letI := L.commRing
    letI := L.algebra
    let ι := L.presentation.polynomialMap
    let s : ℤ := ramificationIndex (r : ℤ) (Int.ofNat_le.mpr hr)
    fourierInitialScalars r j hr L =
      (ι (algebraMap ℂ _ (lambdaPhase r j) * LaurentPolynomial.T (-(s / ((r : ℤ) - 1)))),
        ι (algebraMap ℂ _ (Complex.ofReal (qAmplitude r) * qPhase r j) *
          LaurentPolynomial.T (((r : ℤ) * s) / (2 * ((r : ℤ) - 1))))) := by
  rfl

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
