module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra

@[expose] public section

open CategoryTheory AlgebraicGeometry
universe u v

attribute [local instance] MvPolynomial.gradedAlgebra

/-- A basis identifies the projective spectrum of the corresponding polynomial ring with that of the symmetric algebra, via the graded basis equivalence sending each generator to its coordinate. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.basis_proj_comparison"]
noncomputable def HodgeAtoms.basisProjComparison (R M : Type (max u v)) (ι : Type v) [CommRing R]
    [AddCommGroup M] [Module R M]
    [gradedRing : GradedRing (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)]
    (b : Module.Basis ι R M) :
    Proj (MvPolynomial.homogeneousSubmodule ι R) ≅
      Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) := by
  let e := SymmetricAlgebra.equivMvPolynomial b
  let f : TauCeti.SymmetricAlgebra.homogeneousSubmodule R M →+*ᵍ
      MvPolynomial.homogeneousSubmodule ι R :=
    ⟨e.toRingEquiv.toRingHom, fun h => (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff R M b _ _).2 h⟩
  let g : MvPolynomial.homogeneousSubmodule ι R →+*ᵍ
      TauCeti.SymmetricAlgebra.homogeneousSubmodule R M :=
    ⟨e.symm.toRingEquiv.toRingHom, fun h =>
      (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff R M b _ _).1 (by simpa [e, ← MvPolynomial.mem_homogeneousSubmodule] using h)⟩
  exact Proj.mapIso f g e.apply_symm_apply e.symm_apply_apply
