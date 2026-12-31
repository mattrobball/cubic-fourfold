module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.line_criterion
public import TauCeti.RingTheory.MvPolynomial.Finrank
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.generic_line
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.monomial_family

public section

namespace HodgeAtoms

/-- **Noether-Lefschetz for cubic fourfolds, in coordinates.** In the space of the coefficient vectors
of cubic forms in six variables there are a ball and a residual set such that each vector in both is the
vector of coefficients of a smooth cubic fourfold on which the rational classes of type `(2,2)` are the
rational multiples of the square of the hyperplane class. -/
@[blueprint "nl_residual_coefficients"]
theorem cubicHodgeLine_residual [Fintype {d : Fin 6 →₀ ℕ // d.degree = 3}] :
    ∃ (a₀ : {d : Fin 6 →₀ ℕ // d.degree = 3} → ℂ) (r : ℝ), 0 < r ∧
      ∃ Good ∈ residual ({d : Fin 6 →₀ ℕ // d.degree = 3} → ℂ), ∀ a ∈ Metric.ball a₀ r ∩ Good,
        ∃ E : SmoothCubicEquation,
          E.form = ((TauCeti.homogeneousMonomialBasis (σ := Fin 6) (R := ℂ) 3).equivFun.symm a :
            MvPolynomial (Fin 6) ℂ) ∧
          cubicHodgeClassesInHyperplaneSquareLine E.form E.ne_zero E.mem_homogeneous E.smooth := by
  obtain ⟨P, hP, hsum, hspan⟩ := exists_monomialFamily
  obtain ⟨a₀, r, hr, Good, hGood, h⟩ :=
    SmoothCubicEquation.exists_ball_residual_line P hP hspan
  refine ⟨a₀, r, hr, Good, hGood, fun a ha => ?_⟩
  obtain ⟨E, hE, hline⟩ := h a ha
  exact ⟨E, hE.trans (hsum a), hline⟩

end HodgeAtoms
