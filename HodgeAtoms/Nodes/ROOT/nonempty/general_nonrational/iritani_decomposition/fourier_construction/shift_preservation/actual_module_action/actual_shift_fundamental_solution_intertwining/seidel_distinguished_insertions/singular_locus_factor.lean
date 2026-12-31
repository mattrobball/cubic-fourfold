module

public import TauCeti.AlgebraicGeometry.Curves.SingularLocus.Smooth

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- A point of a relative curve over `Spec R` whose image in `X` lies in the singular locus
is not in the smooth locus of `X` over `Spec R`. The factorization of `p` through the
singular-locus subscheme exhibits `p pt` as a point of the support of the singular locus,
which is the complement of the smooth locus. -/
theorem notMem_smoothLocus_of_factor_singularLocus {R : Type u} [CommRing R]
    (X : Scheme.{u}) [X.Over (Spec (.of R))]
    [SyntomicOfRelativeDimension 1 (X ↘ Spec (.of R))]
    (p : Spec (.of R) ⟶ X)
    (y : Spec (.of R) ⟶ (X.singularLocus R).subscheme)
    (h : y ≫ (X.singularLocus R).subschemeι = p) (pt : Spec (.of R)) :
    p pt ∉ (X ↘ Spec (.of R)).smoothLocus := by
  have hsp : p pt ∈ (X.singularLocus R).support := by
    have hpt : p pt = (X.singularLocus R).subschemeι (y pt) := by
      rw [← Scheme.Hom.comp_apply, h]
    rw [hpt]
    have hmem : (X.singularLocus R).subschemeι (y pt) ∈ Set.range (X.singularLocus R).subschemeι :=
      ⟨y pt, rfl⟩
    rw [Scheme.IdealSheafData.range_subschemeι] at hmem
    exact SetLike.mem_coe.mp hmem
  exact (X.mem_support_singularLocus_iff_notMem_smoothLocus (p pt)).mp hsp

end HodgeAtoms

