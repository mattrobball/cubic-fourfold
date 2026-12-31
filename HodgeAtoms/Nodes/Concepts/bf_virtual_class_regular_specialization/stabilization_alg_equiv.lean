module

public import Mathlib.RingTheory.MvPolynomial.Ideal
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import TauCeti.RingTheory.Ideal.AssociatedGraded

import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.polynomial_stabilization
public section
open MvPolynomial
open scoped TensorProduct
namespace HodgeAtoms.Stack

/-- Add the symbols of the new variables to the old normal cone. -/
theorem regularSpecialization_stabilizationAlgEquiv {R : Type} [CommRing R]
    (J : Ideal R) {B : Type} [AddCommGroup B] [Module (R ⧸ J) B] {n : ℕ}
    (e : Module.Basis (Fin n) (R ⧸ J) B) (K : Ideal (MvPolynomial (Fin n) R))
    (hK : K = J.map C ⊔ idealOfVars (Fin n) R) (hJK : J ≤ K.comap C)
    (hX : ∀ i : Fin n, X i ∈ K ^ 1) :
    let _ : Algebra R (SymmetricAlgebra (R ⧸ J) B ⊗[R ⧸ J] J.AssociatedGraded) :=
      ((algebraMap (R ⧸ J) (SymmetricAlgebra (R ⧸ J) B ⊗[R ⧸ J] J.AssociatedGraded)).comp
        (Ideal.Quotient.mk J)).toAlgebra' (fun r x => Algebra.commutes (Ideal.Quotient.mk J r) x)
    let aK : Algebra R K.AssociatedGraded :=
      ((algebraMap (MvPolynomial (Fin n) R) K.AssociatedGraded).comp C).toAlgebra' (fun _ x => mul_comm _ x)
    let _ : SMul R K.AssociatedGraded := aK.toSMul
    ∃ E : (SymmetricAlgebra (R ⧸ J) B ⊗[R ⧸ J] J.AssociatedGraded) ≃ₐ[R] K.AssociatedGraded,
      (∀ i, E (SymmetricAlgebra.ι (R ⧸ J) B (e i) ⊗ₜ[R ⧸ J] (1 : J.AssociatedGraded)) =
        Ideal.AssociatedGraded.mk K 1 ⟨X i, hX i⟩) ∧
      (∀ z, E ((1 : SymmetricAlgebra (R ⧸ J) B) ⊗ₜ[R ⧸ J] z) =
        Ideal.AssociatedGraded.map C hJK z) := by
  intro a b c
  obtain ⟨E,hx,hz,hc⟩ := regularSpecialization_polynomialStabilization J e K hK hJK hX
  exact ⟨AlgEquiv.ofCommutes (R := R) E (fun r => hc r), hx, hz⟩

end HodgeAtoms.Stack
