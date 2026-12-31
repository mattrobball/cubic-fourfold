module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Hironaka.Scheme.BlowUp.Rees.Irrelevant
public import TauCeti.RingTheory.ReesAlgebra.Grading

public section

open AlgebraicGeometry

namespace HodgeAtoms

/-- The standard opens of Proj of the Rees algebra at the degree-one monomials
`a t`, for `a` in the ideal, cover the projective spectrum. -/
@[blueprint "rees_monomial_degree_one_cover"]
theorem rees_monomial_degree_one_cover {R : Type*} [CommRing R] (I : Ideal R) :
    ⨆ a : I, Proj.basicOpen (reesAlgebra.grading I)
      (reesAlgebra.monomialDegreeOne a.property) = ⊤ := by
  have hda_eq : ∀ a : I, reesAlgebra.degreeOne I a =
      reesAlgebra.monomialDegreeOne a.property := by
    intro a
    apply Subtype.ext
    simp [reesAlgebra.coe_degreeOne, reesAlgebra.coe_monomialDegreeOne]
  have hr : Set.range (⇑(reesAlgebra.degreeOne I)) =
      Set.range (fun a : I => reesAlgebra.monomialDegreeOne a.property) := by
    rw [funext hda_eq]
  have hirr := reesAlgebra.irrelevant_le_span_degreeOne I
  rw [hr] at hirr
  exact Proj.iSup_basicOpen_eq_top (reesAlgebra.grading I) _ hirr

end HodgeAtoms
