module
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public section
open AlgebraicGeometry CategoryTheory
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false in
/-- Restriction of scalars from the target to the stabilized affine chart. -/
theorem regularSpecialization_pointScalars {Y U P T : Scheme.{0}}
    (a : Y ⟶ U) (i : U ⟶ P) (r : P ⟶ T) (I : Ideal Γ(P, ⊤))
    (k : (Γ(P, ⊤) ⧸ I) ≃+* Γ(U, ⊤)) (hk : ∀ x, k (Ideal.Quotient.mk I x) = i.appTop x)
    (q : ℕ) {S : Type} [CommRing S] [Algebra (Γ(P, ⊤) ⧸ I) S] :
    let R := Γ(P, ⊤) ⧸ I
    let A := MvPolynomial (Fin q) Γ(P, ⊤)
    letI : Algebra A S :=
      ((algebraMap R S).comp ((Ideal.Quotient.mk I).comp MvPolynomial.constantCoeff)).toAlgebra
    letI := (a.appTop.hom.comp k.toRingHom).toAlgebra
    ∀ f : Γ(Y, ⊤) →ₐ[R] S,
      (MvPolynomial.C : Γ(P, ⊤) →+* A).Flat ∧
      f.toRingHom.comp (a ≫ i ≫ r).appTop.hom =
        (algebraMap A S).comp (MvPolynomial.C.comp r.appTop.hom) := by
  intro R A f
  letI := (a.appTop.hom.comp k.toRingHom).toAlgebra
  refine ⟨RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat Γ(P, ⊤) A), ?_⟩
  ext x
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
  change f (a.appTop (i.appTop (r.appTop x))) =
    algebraMap R S (Ideal.Quotient.mk I (MvPolynomial.constantCoeff (MvPolynomial.C (σ := Fin q) (r.appTop x))))
  rw [MvPolynomial.constantCoeff_C, ← hk]
  exact f.commutes _
end HodgeAtoms.Stack
