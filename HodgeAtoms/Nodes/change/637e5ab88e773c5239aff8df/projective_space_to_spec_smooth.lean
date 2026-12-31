module

public meta import HodgeAtoms.Blueprint.Attr
public import Oka.AlgebraicGeometry.ProjectiveSpace.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

@[expose] public section

namespace HodgeAtoms

open CategoryTheory AlgebraicGeometry

/-- The structure morphism of the standard projective space `P^n_R = Proj R[X_0, ..., X_n]` to
`Spec R` is smooth of relative dimension `n`, for every commutative ring `R`. -/
@[blueprint "change.637e5ab88e773c5239aff8df.projective_space_to_spec_smooth"]
theorem projectiveSpace_toSpec_smoothOfRelativeDimension (n : ℕ) (R : Type*) [CommRing R] :
    SmoothOfRelativeDimension n (AlgebraicGeometry.ProjectiveSpace.toSpec n R) := by
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension n) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
      (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n))
  rw [IsZariskiLocalAtSource.iff_of_openCover (P := @SmoothOfRelativeDimension n)
    (AlgebraicGeometry.ProjectiveSpace.affineOpenCover n R).openCover]
  change ∀ i : Fin (n + 1), SmoothOfRelativeDimension n
    (AlgebraicGeometry.ProjectiveSpace.chart i ≫ AlgebraicGeometry.ProjectiveSpace.toSpec n R)
  intro i
  rw [AlgebraicGeometry.ProjectiveSpace.chart_toSpec,
    HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension n)]
  refine RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _ ?_
  change RingHom.IsStandardSmoothOfRelativeDimension n (MvPolynomial.C : R →+* MvPolynomial (Fin n) R)
  rw [← MvPolynomial.algebraMap_eq, RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  infer_instance

end HodgeAtoms

end
