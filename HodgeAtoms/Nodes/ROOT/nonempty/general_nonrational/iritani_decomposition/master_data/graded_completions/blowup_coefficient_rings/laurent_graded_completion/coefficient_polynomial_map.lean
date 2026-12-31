module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api

public section

universe u

namespace HodgeAtoms.BlowupCoefficientRings

variable {R : Type u} [CommRing R] {degZ degA : ℤ}
  {K0 : Type u} [CommRing K0] [Algebra R K0] {G : ℤ → Submodule R K0}

/-- The coefficient reader on the image of a homogeneous Laurent polynomial computes its
polynomial coefficient. -/
@[blueprint "HodgeAtoms.BlowupCoefficientRings.LaurentCompletionPresentation.coefficient_polynomialMap_of_homogeneous"]
theorem LaurentCompletionPresentation.coefficient_polynomialMap_of_homogeneous
    (p : LaurentCompletionPresentation R degZ degA K0 G)
    (w : ℤ) (f : LaurentPolynomial (Polynomial R))
    (hf : ∀ (k : ℤ) (j : ℕ), (f.coeff k).coeff j ≠ 0 →
      (j : ℤ) * degZ + k * degA = w)
    (j : ℕ) (k : ℤ) :
    p.coefficient j k (p.polynomialMap f) = (f.coeff k).coeff j := by
  by_cases hw : w = (j : ℤ) * degZ + k * degA
  · subst w
    rw [p.polynomialMap_eq _ ⟨f, hf⟩]
    exact p.coefficient_eq j k _ ⟨f, hf⟩
      (TauCeti.ModuleTower.coe_toLimQuotients_apply _ _ _ _)
  · rw [p.polynomialMap_eq w ⟨f, hf⟩, p.coefficient_eq_zero j k w _ hw]
    by_contra h
    exact hw (hf k j (Ne.symm h)).symm

end HodgeAtoms.BlowupCoefficientRings
