module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.cubic_vanishing_direction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.cubic_plane_linear_forms

@[expose] public section

namespace HodgeAtoms

/-- Four linear equations for a line through a given projective point on a cubic. -/
@[blueprint "cubic_line_through_point"]
theorem cubicLineThroughPoint (F : MvPolynomial (Fin 6) ℂ) (hF : F.IsHomogeneous 3)
    (p : Fin 6 → ℂ) (hp : p ≠ 0) (hpF : MvPolynomial.eval p F = 0) :
    ∃ ell : Fin 4 → MvPolynomial (Fin 6) ℂ,
      (∀ i, (ell i).IsHomogeneous 1) ∧ LinearIndependent ℂ ell ∧
      (∀ i, MvPolynomial.eval p (ell i) = 0) ∧ F ∈ Ideal.span (Set.range ell) := by
  obtain ⟨v, hv, hvvanish⟩ := cubicVanishingDirection F hF p hp hpF
  exact cubicPlaneLinearForms F hF p v hp hv hvvanish

end HodgeAtoms
