module

public import TauCeti.RingTheory.GradedAlgebra.Quotient
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

public meta import HodgeAtoms.Blueprint.Attr

@[expose] public section

noncomputable section

namespace HodgeAtoms

/-- The ℤ-grading on the quotient algebra `A = ℂ[x₀,…,x₅] / (F)` extending the
quotient ℕ-grading. For `n ≥ 0` the degree-`n` piece is the image of the degree-`n`
polynomials under the quotient map, and for `n < 0` the piece is zero. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.quotient_sheaf_pushforward.child1"]
def quotientAlgebraIntegerGrading
    (F : MvPolynomial (Fin 6) ℂ) (_hF : F ≠ 0)
    (_hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3) :
    ℤ → Submodule ℂ (MvPolynomial (Fin 6) ℂ ⧸ Ideal.span {F}) :=
  fun n =>
    if 0 ≤ n then
      TauCeti.GradedAlgebra.quotientPiece
        (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (Ideal.span {F}) n.toNat
    else
      ⊥

end HodgeAtoms
