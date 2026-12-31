module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.laurent_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.parameter.curve_monomial.laurent_coefficient

public section
namespace HodgeAtoms
open BlowupCoefficientRings
open scoped TensorProduct Classical
local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIndex[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])
local notation "BulkPoly[" R ", " d "]" =>
  (MvPolynomial EvenIdx[d] R ⊗[R] ExteriorAlgebra R (OddIdx[d] →₀ R))

/-- A Laurent coefficient test on the underlying ambient curves recognizes the
canonical curve monomial in the completed cone. -/
theorem eq_canonicalLaurentCurve_of_coefficients {degA : ℤ} (hneg : degA < 0)
    (L : LaurentGradedCompletionData ℂ 2 degA)
    {M : Type} [AddCommMonoid M] {Q : AddSubmonoid M}
    {degM : Q →+ ℤ} {wt : Q →+ ℝ} {db : {a : ℕ // 0 < a} → ℕ} :
    letI : CommRing L.carrier := L.commRing
    letI : Algebra ℂ L.carrier := L.algebra
    ∀ (data : ConeBulkCompletionData ℂ L.carrier L.grading Q degM wt db)
      (x : coneBulkCompletedAlgebra data) (a : Q) (n : ℤ),
      (∀ (q : Q) (mb : BulkIndex[db]) (j : ℕ) (k : ℤ),
        let p := q.val = a.val ∧ mb = (0, ∅) ∧ j = 0 ∧ k = n
        let c := L.presentation.coefficient j k (coneBulkCoefficient data q mb x)
        (p → c = 1) ∧ (¬p → c = 0)) →
      x = degreewiseCompletionCanonicalMap data.quotData
        ((L.presentation.polynomialMap (LaurentPolynomial.T n) ⊗ₜ[ℂ]
          AddMonoidAlgebra.single a (1 : ℂ)) ⊗ₜ[ℂ] (1 : BulkPoly[ℂ,db])) := by
  let : CommRing L.carrier := L.commRing
  let : Algebra ℂ L.carrier := L.algebra
  intro data x a n hx
  refine coneBulk_eq_of_laurentCoefficient L data x _ fun q mb j k => ?_
  rw [canonicalLaurentCurveCoefficient hneg L data a n q mb j k]
  by_cases hp : q = a ∧ mb = (0, ∅) ∧ j = 0 ∧ k = n
  · rw [ite_eq_left hp]
    exact (hx q mb j k).1 ⟨congrArg Subtype.val hp.1, hp.2⟩
  · rw [ite_eq_right hp]
    exact (hx q mb j k).2 fun h => hp ⟨Subtype.ext h.1, h.2⟩

end HodgeAtoms
