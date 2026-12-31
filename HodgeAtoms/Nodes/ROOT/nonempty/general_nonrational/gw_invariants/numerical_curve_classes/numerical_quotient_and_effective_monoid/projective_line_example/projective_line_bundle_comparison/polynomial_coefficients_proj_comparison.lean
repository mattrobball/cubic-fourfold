module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

public section
open CategoryTheory AlgebraicGeometry
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

/-- A ring isomorphism induces the corresponding isomorphism of polynomial projective spectra, contravariantly, preserving each homogeneous coordinate. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.polynomial_coefficients_proj_comparison"]
noncomputable def HodgeAtoms.polynomialCoefficientsProjComparison (R S ι : Type u)
    [CommRing R] [CommRing S] (e : R ≃+* S) :
    Proj (MvPolynomial.homogeneousSubmodule ι S) ≅
      Proj (MvPolynomial.homogeneousSubmodule ι R) := by
  let E := MvPolynomial.mapEquiv ι e
  let f : MvPolynomial.homogeneousSubmodule ι R →+*ᵍ MvPolynomial.homogeneousSubmodule ι S :=
    ⟨E.toRingHom, fun h => (MvPolynomial.IsHomogeneous.map h e.toRingHom)⟩
  let g : MvPolynomial.homogeneousSubmodule ι S →+*ᵍ MvPolynomial.homogeneousSubmodule ι R :=
    ⟨E.symm.toRingHom, fun h => (MvPolynomial.IsHomogeneous.map h e.symm.toRingHom)⟩
  exact Proj.mapIso f g E.apply_symm_apply E.symm_apply_apply
