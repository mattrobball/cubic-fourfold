module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.Ideal.AssociatedGraded
public import Mathlib.RingTheory.FiniteType

public section

namespace HodgeAtoms

/-- Finite generators of the ideal give a polynomial surjection over the
quotient ring, so its associated graded algebra is of finite type over the base. -/
@[blueprint "associated_graded_finite_type_of_fg"]
theorem associatedGradedFiniteTypeOfFG {R : Type*} [CommRing R] (I : Ideal R) (hI : I.FG) :
    Algebra.FiniteType R I.AssociatedGraded := by
  obtain ⟨n, a, ha⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hI
  have hmem (i : Fin n) : a i ∈ I := ha ▸ Submodule.subset_span (Set.mem_range_self i)
  apply Algebra.FiniteType.trans (S := R ⧸ I) inferInstance
  exact Algebra.FiniteType.of_surjective (Ideal.AssociatedGraded.mvPolynomialHom I hmem)
    (Ideal.AssociatedGraded.mvPolynomialHom_surjective hmem ha.ge)

end HodgeAtoms
