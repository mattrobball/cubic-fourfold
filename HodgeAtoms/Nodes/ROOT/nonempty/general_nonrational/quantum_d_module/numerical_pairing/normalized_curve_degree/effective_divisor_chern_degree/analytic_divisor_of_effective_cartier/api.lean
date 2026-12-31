module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.effective_divisor_chern_degree.analytic_divisor_of_effective_cartier
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.effective_divisor_chern_degree.analytic_divisor_of_effective_cartier

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- At each complex point there are an affine open containing the point and a
regular generator of `I` on it which evaluate in the algebraic local chart to a
function of finite analytic order, and that natural order is the coefficient of
the analytic divisor at the point. -/
theorem analyticDivisorEquations
    (C : Over (Spec ↧ℂ)) [SmoothOfRelativeDimension 1 C.hom]
    [IsProjective C.hom] [ConnectedSpace C.left]
    (I : C.left.IdealSheafData) (hI : I.IsEffectiveCartierIdeal) :
    ∃ (U : ComplexPoint C → C.left.affineOpens)
      (g : ∀ p : ComplexPoint C, Γ(C.left, U p)),
      (∀ p : ComplexPoint C, p.underlying ∈ (U p).1) ∧
      (∀ p : ComplexPoint C, g p ∈ nonZeroDivisors Γ(C.left, U p)) ∧
      (∀ p : ComplexPoint C, I.ideal (U p) = Ideal.span {g p}) ∧
      (∀ p : ComplexPoint C,
        analyticOrderAt
          (fun z : ℂ => Point.evaluate (U p).1 (g p)
            ((ComplexPoint.localChart C 1 p).symm (fun _ => z)))
          (ComplexPoint.localChart C 1 p p 0) ≠ ⊤) ∧
      (∀ p : ComplexPoint C,
        (analyticDivisorOfEffectiveCartier C I hI).val p =
          (analyticOrderNatAt
            (fun z : ℂ => Point.evaluate (U p).1 (g p)
              ((ComplexPoint.localChart C 1 p).symm (fun _ => z)))
            (ComplexPoint.localChart C 1 p p 0) : ℤ)) := by
  classical
  unfold analyticDivisorOfEffectiveCartier
  extract_lets
  refine ⟨_, _,
    fun p => (hI p.underlying).choose_spec.1,
    fun p => (hI p.underlying).choose_spec.2.choose_spec.1,
    fun p => (hI p.underlying).choose_spec.2.choose_spec.2,
    fun p => ?_, fun p => ?_⟩
  · exact (analyticCartierSupportFinite C I _ _
      (fun p => (hI p.underlying).choose_spec.1)
      (fun p => (hI p.underlying).choose_spec.2.choose_spec.1)
      (fun p => (hI p.underlying).choose_spec.2.choose_spec.2)).2.2 p
  · show (Finsupp.ofSupportFinite _ _ : ComplexPoint C → ℤ) p = _
    rw [Finsupp.ofSupportFinite_coe]

end HodgeAtoms
