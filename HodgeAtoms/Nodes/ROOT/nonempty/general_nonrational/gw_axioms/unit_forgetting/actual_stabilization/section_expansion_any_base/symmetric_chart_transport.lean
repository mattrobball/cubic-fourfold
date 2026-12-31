module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.LinearAlgebra.SymmetricAlgebra.Basic

public section

namespace HodgeAtoms.Stack

open SymmetricAlgebra

universe u

/-- Changing scalars by an isomorphism preserves the dehomogenized chart,
including its coefficients and all normalized linear coordinates. -/
theorem symmetricChart_semilinearEquiv
    {R S M N : Type u} [CommRing R] [CommRing S]
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module S N]
    (e : R →+* S) {i : S →+* R} [RingHomInvPair e i] [RingHomInvPair i e] (E : M ≃ₛₗ[e] N) (m : M) :
    let I := Ideal.span {ι R M m - 1}
    let J := Ideal.span {ι S N (E m) - 1}
    ∃ φ : SymmetricAlgebra R M ⧸ I ≃+* SymmetricAlgebra S N ⧸ J,
      (∀ r, φ (algebraMap R _ r) = algebraMap S _ (e r)) ∧
      ∀ x, φ (Ideal.Quotient.mk I (ι R M x)) = Ideal.Quotient.mk J (ι S N (E x)) := by
  intro I J
  have build {A B P Q : Type u} [CommRing A] [CommRing B]
      [AddCommGroup P] [AddCommGroup Q] [Module A P] [Module B Q]
      (d : A →+* B) {j : B →+* A} [RingHomInvPair d j] [RingHomInvPair j d] (D : P ≃ₛₗ[d] Q) :
      ∃ f : SymmetricAlgebra A P →+* SymmetricAlgebra B Q,
        (∀ a, f (algebraMap A _ a) = algebraMap B _ (d a)) ∧
        ∀ x, f (ι A P x) = ι B Q (D x) := by
    let _ : Algebra A (SymmetricAlgebra B Q) :=
      ((algebraMap B (SymmetricAlgebra B Q)).comp d).toAlgebra
    let l : P →ₗ[A] SymmetricAlgebra B Q :=
      { toFun := fun x => ι B Q (D x)
        map_add' := by intros; rw [map_add, map_add]
        map_smul' := by
          intro a x
          change ι B Q (D (a • x)) = a • ι B Q (D x)
          rw [D.map_smulₛₗ, map_smul, Algebra.smul_def, Algebra.smul_def]
          rfl }
    exact ⟨(lift l).toRingHom, (lift l).commutes, fun x => lift_ι_apply l x⟩
  obtain ⟨f, hf, hι⟩ := build e E
  obtain ⟨g, hg, hκ⟩ := build i E.symm
  have fg : f.comp g = RingHom.id _ := by
    apply SymmetricAlgebra.ringHom_ext
    · ext s
      change f (g (algebraMap S _ s)) = algebraMap S _ s
      rw [hg, hf, RingHomInvPair.comp_apply_eq]
    · intro x
      change f (g (ι S N x)) = ι S N x
      rw [hκ, hι, E.apply_symm_apply]
  have gf : g.comp f = RingHom.id _ := by
    apply SymmetricAlgebra.ringHom_ext
    · ext r
      change g (f (algebraMap R _ r)) = algebraMap R _ r
      rw [hf, hg, RingHomInvPair.comp_apply_eq]
    · intro x
      change g (f (ι R M x)) = ι R M x
      rw [hι, hκ, E.symm_apply_apply]
  let F := RingEquiv.ofRingHom f g fg gf
  have hIJ : J = Ideal.map (F : SymmetricAlgebra R M →+* SymmetricAlgebra S N) I := by
    change J = Ideal.map f (Ideal.span {ι R M m - 1})
    rw [Ideal.map_span, Set.image_singleton, map_sub, map_one, hι]
  refine ⟨Ideal.quotientEquiv I J F hIJ, ?_, ?_⟩
  · intro r
    exact congrArg (Ideal.Quotient.mk J) (hf r)
  · intro x
    exact congrArg (Ideal.Quotient.mk J) (hι x)

end HodgeAtoms.Stack
