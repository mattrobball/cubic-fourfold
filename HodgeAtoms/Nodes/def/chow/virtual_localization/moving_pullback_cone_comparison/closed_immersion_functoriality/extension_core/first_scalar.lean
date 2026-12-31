module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AffineScheme.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public section
open CategoryTheory AlgebraicGeometry
namespace HodgeAtoms.Stack

/-- The projection of an affine polynomial chart pulls a base section back
to its constant polynomial in the chosen ring coordinates. -/
theorem coneSpecialization_firstScalar {R σ : Type} [CommRing R]
    {U : Scheme.{0}} [IsAffine U] (e : R ≃+* Γ(U, ⊤))
    (p : Spec (.of (MvPolynomial σ R)) ⟶ U)
    (hp : p = Spec.map (CommRingCat.ofHom MvPolynomial.C) ≫
      Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ U.isoSpec.inv)
    (a : R) :
    p.appTop (e a) = (Scheme.ΓSpecIso (.of (MvPolynomial σ R))).inv (MvPolynomial.C a) := by
  subst p
  rw [Scheme.Hom.comp_appTop,Scheme.Hom.comp_appTop,Scheme.isoSpec_inv_appTop,
    ← Scheme.ΓSpecIso_inv_naturality,Category.assoc,← Scheme.ΓSpecIso_inv_naturality]
  change (Scheme.ΓSpecIso (.of (MvPolynomial σ R))).inv (MvPolynomial.C (e.symm (e a))) = _
  rw [e.symm_apply_apply]
end HodgeAtoms.Stack
