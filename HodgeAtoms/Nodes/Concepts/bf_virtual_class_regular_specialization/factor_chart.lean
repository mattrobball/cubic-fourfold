module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.signed_factor

public section
open CategoryTheory AlgebraicGeometry Opposite
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- On a stabilized affine bundle chart, the signed section test is
equivalent to scheme factorization through the cone. -/
theorem regularSpecialization_factorChart {R A D B : Type} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup D] [Module R D]
    [CommRing B] [Algebra R B] {Y : Scheme.{0}} [IsAffine Y] [Algebra R Γ(Y, ⊤)]
    (e : SymmetricAlgebra R A ≃ₐ[R] Γ(Y, ⊤))
    (F : SymmetricAlgebra R (A × D) →ₐ[R] B) :
    let g := (SymmetricAlgebra.lift ((SymmetricAlgebra.ι R (A × D)).comp
      (LinearMap.inl R A D))).comp e.symm.toAlgHom
    ∀ {S : Scheme.{0}} [Algebra R Γ(S, ⊤)] (y : S ⟶ Spec (.of (SymmetricAlgebra R (A × D)))),
      let z := y ≫ Spec.map (CommRingCat.ofHom g.toRingHom) ≫ Y.isoSpec.inv
      ∀ (m : A →ₗ[R] Γ(S, ⊤)) (P : Prop),
        (∀ r, z.appTop (algebraMap R Γ(Y, ⊤) r) = algebraMap R Γ(S, ⊤) r) →
        (∀ a, -(m a) = z.appTop (e (SymmetricAlgebra.ι R A a))) →
        (∀ q : D →ₗ[R] Γ(S, ⊤), P ↔
          ∃ h : B →ₐ[R] Γ(S, ⊤), h.comp F = SymmetricAlgebra.lift ((-m).coprod q)) →
        (P ↔ ∃ w : S ⟶ Spec (.of B), w ≫ Spec.map (CommRingCat.ofHom F.toRingHom) = y) := by
  intro g S _ y z m P hr hm hp
  let u := ((Scheme.ΓSpecIso (.of (SymmetricAlgebra R (A × D)))).inv ≫ y.appTop).hom
  have hi : Y.isoSpec.inv.appTop = (Scheme.ΓSpecIso Γ(Y, ⊤)).inv := by
    rw [← cancel_mono Y.isoSpec.hom.appTop, ← Scheme.Hom.comp_appTop, Iso.hom_inv_id]
    change Scheme.Hom.appTop (𝟙 Y) = _ ≫ Y.toSpecΓ.appTop
    rw [Scheme.toSpecΓ_appTop, Iso.inv_hom_id]
    rfl
  have hz : ∀ b, z.appTop b = u (g b) := by
    intro b
    dsimp only [z]
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, hi,
      ← Scheme.ΓSpecIso_inv_naturality]
    rfl
  have h₁ : ∀ r, u (algebraMap R (SymmetricAlgebra R (A × D)) r) =
      algebraMap R Γ(S, ⊤) r := by
    intro r
    rw [← g.commutes, ← hz, hr]
  have h₂ : ∀ a, u (SymmetricAlgebra.ι R (A × D) (a, 0)) = -m a := by
    intro a
    rw [hm, hz]
    dsimp only [g, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
    rw [AlgEquiv.symm_apply_apply, SymmetricAlgebra.lift_ι_apply]
    rfl
  obtain ⟨q, hq⟩ := regularSpecialization_signedFactor F y m h₁ h₂
  exact (hp q).trans hq

end HodgeAtoms.Stack
