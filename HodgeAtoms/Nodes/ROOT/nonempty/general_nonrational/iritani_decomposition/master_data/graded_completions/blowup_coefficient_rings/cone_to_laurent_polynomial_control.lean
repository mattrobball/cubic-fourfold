module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_to_laurent_poly_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_to_laurent_polynomial_control.map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_to_laurent_polynomial_control.vanishing

@[expose] public section

open scoped TensorProduct

namespace HodgeAtoms.BlowupCoefficientRings

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIndex[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])
local notation "BulkPoly[" R ", " d "]" =>
  (MvPolynomial EvenIdx[d] R ⊗[R] ExteriorAlgebra R (OddIdx[d] →₀ R))

local notation "ConePoly[" R ", " S ", " M ", " d "]" =>
  ((S ⊗[R] AddMonoidAlgebra R M) ⊗[R] BulkPoly[R, d])
/-- Polynomial substitution followed by Laurent inclusion respects the homogeneous pieces
and sends some source filtration level to zero at each finite target coefficient precision. -/
@[blueprint "cone_to_laurent_polynomial_control"]
theorem coneToLaurentPolynomialControl
    (R : Type) [CommRing R]
    (degZ : ℤ) (hdegZ : 0 < degZ)
    (degA : ℤ) (hdegA : degA < 0)
    (S : Type) [CommRing S] [Algebra R S] (GS : ℤ → Submodule R S)
    (laur : LaurentCompletionPresentation R degZ degA S GS)
    (d : {a : ℕ // 0 < a} → ℕ)
    (GPoly : ℤ → Submodule R (Polynomial R))
    (hGPoly : ∀ w (p : Polynomial R), p ∈ GPoly w ↔ ∀ j : ℕ, p.coeff j ≠ 0 → (j : ℤ) * degZ = w)
    (M_src : Type) [AddCommMonoid M_src]
    (degSrc : M_src →+ ℤ) (wtSrc : M_src →+ ℝ)
    (M_tgt : Type) [AddCommMonoid M_tgt]
    (degTgt : M_tgt →+ ℤ) (wtTgt : M_tgt →+ ℝ)
    (src : ConeBulkCompletionData R (Polynomial R) GPoly M_src degSrc wtSrc d)
    (tgt : ConeBulkCompletionData R S GS M_tgt degTgt wtTgt d)
    (π : M_src →+ M_tgt) (ν : M_src →+ ℤ)
    (hdeg : ∀ c : M_src, degTgt (π c) + ν c * degA = degSrc c)
    (hcutoff : ∀ (w : ℤ) (N M : ℕ), ∃ K : ℕ,
      ∀ (j : ℕ) (c : M_src)
        (mb : ({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
              Finset {a : {n : ℕ // 0 < n} // Odd (d a)}),
        (j : ℤ) * degZ + degSrc c + (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1 = w →
        ((∀ a : {a : {n : ℕ // 0 < n} // Even (d a)},
            (a.1.1 ≤ N + 1 → mb.1 a < N + 1) ∧ (N + 1 < a.1.1 → mb.1 a = 0)) ∧
         (∀ a ∈ mb.2, a.1.1 ≤ N + 1 ∧ 0 < N)) →
        wtTgt (π c) < ((N + 1 : ℕ) : ℝ) →
        ν c < (M : ℤ) →
        wtSrc c < ((K + 1 : ℕ) : ℝ)) :
    ∃ (F : ConePoly[R, Polynomial R, M_src, d] →ₐ[R] ConePoly[R, S, M_tgt, d]),
      (∀ (w : ℤ) (a : src.grading w), F a.1 ∈ tgt.grading w) ∧
      (∀ (w : ℤ) (a : src.grading w) (j : ℕ) (k : ℤ) (q : M_tgt) (mb : BulkIndex[d]),
        laur.1.2.2 j k (coneTensorCoefficient (S := S) d q mb (F a.1)) =
          ((coneTensorCoefficient (S := LaurentPolynomial (Polynomial R)) d q mb
            (coneToLaurentPolyMap R π ν BulkPoly[R, d] a.1)).coeff k).coeff j) ∧
      (∀ (w : ℤ) (N M : ℕ), ∃ K : ℕ,
        ∀ (a : src.grading w), a.1 ∈ src.J K →
        ∀ (j : ℕ) (k : ℤ) (q : M_tgt) (mb : BulkIndex[d]),
          wtTgt q < ((N + 1 : ℕ) : ℝ) → ((∀ a : EvenIdx[d], (a.1.1 ≤ N + 1 → mb.1 a < N + 1) ∧
          (N + 1 < a.1.1 → mb.1 a = 0)) ∧
        (∀ a ∈ mb.2, a.1.1 ≤ N + 1 ∧ 0 < N)) → k < (M : ℤ) →
          laur.1.2.2 j k (coneTensorCoefficient (S := S) d q mb (F a.1)) = 0) := by
  classical
  obtain ⟨F, hgraded, hcoeff⟩ :=
    coneToLaurentPolynomialControlMap R degZ degA S GS laur d GPoly hGPoly
      M_src degSrc wtSrc M_tgt degTgt wtTgt src tgt π ν hdeg
  have hcontrol :=
    coneToLaurentPolynomialControlVanishing R degZ degA S GS laur d GPoly hGPoly
      M_src degSrc wtSrc M_tgt wtTgt src π ν hcutoff F hcoeff
  exact ⟨F, hgraded, hcoeff, hcontrol⟩

end HodgeAtoms.BlowupCoefficientRings
