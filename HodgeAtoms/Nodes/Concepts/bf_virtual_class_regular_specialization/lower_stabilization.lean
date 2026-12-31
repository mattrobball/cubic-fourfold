module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import TauCeti.RingTheory.Ideal.AssociatedGraded

public section
open MvPolynomial
open scoped TensorProduct
namespace HodgeAtoms.Stack

/-- Over the polynomial ambient ring the lower chart uses evaluation at the zero section. -/
theorem regularSpecialization_lowerStabilization {R : Type} [CommRing R] (J : Ideal R)
    {n : ℕ} (K : Ideal (MvPolynomial (Fin n) R)) (hX : ∀ i : Fin n, X i ∈ K ^ 1)
    {S T : Type} [CommRing S] [CommRing T] [Algebra (R ⧸ J) S] [Algebra (R ⧸ J) T]
    (F : S →ₐ[R ⧸ J] T) (hf : Function.Surjective F) (E : T ≃+* K.AssociatedGraded)
    (hc : ∀ r, E (algebraMap (R ⧸ J) T (Ideal.Quotient.mk J r)) =
      algebraMap (MvPolynomial (Fin n) R) K.AssociatedGraded (C r)) :
    letI : Algebra (MvPolynomial (Fin n) R) S :=
      ((algebraMap (R ⧸ J) S).comp ((Ideal.Quotient.mk J).comp constantCoeff)).toAlgebra
    ∃ G : S →ₐ[MvPolynomial (Fin n) R] K.AssociatedGraded,
      Function.Surjective G ∧ G.toRingHom = E.toRingHom.comp F.toRingHom := by
  let a : MvPolynomial (Fin n) R →+* S :=
    (algebraMap (R ⧸ J) S).comp ((Ideal.Quotient.mk J).comp constantCoeff)
  let _ := a.toAlgebra
  let g := E.toRingHom.comp F.toRingHom
  have eq : g.comp a = algebraMap (MvPolynomial (Fin n) R) K.AssociatedGraded := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change E (F (algebraMap (R ⧸ J) S (Ideal.Quotient.mk J
        (constantCoeff (C r : MvPolynomial (Fin n) R))))) = _
      rw [constantCoeff_C, F.commutes, hc]
    · intro i
      have hi : X i ∈ K := by simpa only [pow_one] using hX i
      rw [(Ideal.AssociatedGraded.algebraMap_eq_zero_iff _).mpr hi, RingHom.comp_apply]
      simp [a]
  exact ⟨{ g with commutes' := DFunLike.congr_fun eq }, E.surjective.comp hf, rfl⟩

end HodgeAtoms.Stack
