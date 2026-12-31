module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.p5_pair
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.p5_pair

/-! API for the definitions of `p5_pair`: the unfolding equation of `lineCoeff`. -/

public section

noncomputable section

namespace HodgeAtoms.LineIncidence

/-- Unfolding equation for `lineCoeff`: `lineCoeff F k` is the coefficient of `t ^ k` in the
polynomial `F(x + t y)`, with `x` and `y` the two blocks of six variables. -/
theorem lineCoeff_def (F : MvPolynomial (Fin 6) ℂ) (k : ℕ) :
    lineCoeff F k =
      (MvPolynomial.eval₂ (Polynomial.C.comp MvPolynomial.C)
        (fun r => Polynomial.C (MvPolynomial.X (Sum.inl r)) +
          Polynomial.C (MvPolynomial.X (Sum.inr r)) * Polynomial.X) F).coeff k := by
  rfl

end HodgeAtoms.LineIncidence

end
