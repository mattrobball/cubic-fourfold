module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_groupoid_shear_tau_appTop_ringEquiv
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_groupoid_shear_tau_target_fix
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.groupoid.AffineSchemeGroupoid

public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped TensorProduct

namespace HodgeAtoms.Stack

universe u

/-- The composition and inversion of an affine scheme groupoid give the shear semilinear
equivalence on the tensor square of the arrow algebra, identified with its groupoid formula. -/
@[blueprint "finite_groupoid_shear_phi"]
theorem finite_groupoid_shear_phi
    {V R : Scheme.{u}} [IsAffine V] [IsAffine R]
    (G : AffineSchemeGroupoid V R) :
    let A := Γ(V, ⊤)
    let B := Γ(R, ⊤)
    letI : Algebra A B := G.source.appTop.hom.toAlgebra
    let P := pullback G.target G.source
    let τ : P ⟶ P :=
      pullback.lift
        (pullback.fst G.target G.source ≫ G.inverse)
        G.composition
        (by simp [Category.assoc, G.inverse_target, G.composition_source])
    ∀ (σ : B ≃+* B), (∀ b : B, σ b = G.inverse.appTop.hom b) →
      (∀ a : A, σ (algebraMap A B a) = G.target.appTop.hom a) →
      (∀ a : A, σ (G.target.appTop.hom a) = algebraMap A B a) →
      ∀ (e : B ⊗[A] B ≃+* Γ(P, ⊤)),
        (∀ x y, e (x ⊗ₜ[A] y) =
          (pullback.fst G.target G.source).appTop.hom (σ x) *
            (pullback.snd G.target G.source).appTop.hom y) →
        IsIso τ →
        letI : RingHomInvPair (σ : B →+* B) (σ.symm : B →+* B) :=
          RingHomInvPair.of_ringEquiv σ
        letI : RingHomInvPair (σ.symm : B →+* B) (σ : B →+* B) :=
          RingHomInvPair.of_ringEquiv_symm σ
        ∃ (φ : B ⊗[A] B ≃ₛₗ[(σ : B →+* B)] B ⊗[A] B),
          (∀ x y, φ (x * y) = φ x * φ y) ∧
          (∀ a : A, φ ((1 : B) ⊗ₜ[A] G.target.appTop.hom a) =
              (1 : B) ⊗ₜ[A] G.target.appTop.hom a) ∧
          ∀ z, e (φ z) = τ.appTop.hom (e z) := by
  dsimp
  intro σ hσb hσs hσt e he hIso
  letI : Algebra ↑Γ(V, ⊤) ↑Γ(R, ⊤) := G.source.appTop.hom.toAlgebra
  let P := pullback G.target G.source
  let τ : P ⟶ P :=
    pullback.lift
      (pullback.fst G.target G.source ≫ G.inverse)
      G.composition
      (by simp [Category.assoc, G.inverse_target, G.composition_source])
  obtain ⟨τRing, hτRing⟩ :=
    finite_groupoid_shear_tau_appTop_ringEquiv τ hIso
  obtain hfixτ :=
    finite_groupoid_shear_tau_target_fix G
  letI : RingHomInvPair (σ : ↑Γ(R, ⊤) →+* ↑Γ(R, ⊤)) σ.symm :=
    RingHomInvPair.of_ringEquiv σ
  letI : RingHomInvPair (σ.symm : ↑Γ(R, ⊤) →+* ↑Γ(R, ⊤)) σ :=
    RingHomInvPair.of_ringEquiv_symm σ
  set φRing : ↑Γ(R, ⊤) ⊗[↑Γ(V, ⊤)] ↑Γ(R, ⊤) ≃+*
      ↑Γ(R, ⊤) ⊗[↑Γ(V, ⊤)] ↑Γ(R, ⊤) := (e.trans τRing).trans e.symm with hφRing
  have hcomm : ∀ z, e (φRing z) = τ.appTop.hom (e z) := by
    intro z
    rw [hφRing]
    simp only [RingEquiv.trans_apply, RingEquiv.apply_symm_apply, hτRing]
  have hτfst : ∀ (u : ↑Γ(R, ⊤)),
      τ.appTop.hom ((pullback.fst G.target G.source).appTop.hom u) =
        (pullback.fst G.target G.source).appTop.hom (G.inverse.appTop.hom u) := by
    intro u
    have h1 : τ ≫ pullback.fst G.target G.source =
        pullback.fst G.target G.source ≫ G.inverse := pullback.lift_fst _ _ _
    exact congrArg (fun f : _ => f.hom u) (congrArg Scheme.Hom.appTop h1)
  have hTargetSnd : ∀ w : ↑Γ(V, ⊤),
      τ.appTop.hom ((pullback.snd G.target G.source).appTop.hom
        (G.target.appTop.hom w)) =
      (pullback.snd G.target G.source).appTop.hom (G.target.appTop.hom w) := by
    intro w
    exact congrArg (fun f : _ => f.hom w)
      (congrArg Scheme.Hom.appTop hfixτ)
  have hsmul : ∀ (r : ↑Γ(R, ⊤)) (z : ↑Γ(R, ⊤) ⊗[↑Γ(V, ⊤)] ↑Γ(R, ⊤)),
      φRing (r • z) = (σ : ↑Γ(R, ⊤) →+* ↑Γ(R, ⊤)) r • φRing z := by
    intro r z
    have h1 : ∀ (b : ↑Γ(R, ⊤)) (w : ↑Γ(R, ⊤) ⊗[↑Γ(V, ⊤)] ↑Γ(R, ⊤)),
        b • w = (b ⊗ₜ[↑Γ(V, ⊤)] 1) * w := by
      intro b w
      refine TensorProduct.induction_on
        (motive := fun w => b • w = (b ⊗ₜ[↑Γ(V, ⊤)] 1) * w) w ?_ ?_ ?_
      · simp
      · intro x y
        rw [show b • (x ⊗ₜ[↑Γ(V, ⊤)] y) = (b • x) ⊗ₜ[↑Γ(V, ⊤)] y from rfl, smul_eq_mul,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      · intro w₁ w₂ ih₁ ih₂
        rw [smul_add, mul_add, ih₁, ih₂]
    have key : ∀ b : ↑Γ(R, ⊤), φRing (b ⊗ₜ[↑Γ(V, ⊤)] 1) = σ b ⊗ₜ[↑Γ(V, ⊤)] 1 := by
      intro b
      apply e.injective
      rw [hcomm, he b 1, map_one, mul_one, he (σ b) 1, map_one, mul_one, hτfst, ← hσb]
    rw [h1 r z, map_mul φRing, key, ← h1 (σ r) (φRing z)]
    rfl
  have hfixA : ∀ a : ↑Γ(V, ⊤),
      φRing ((1 : ↑Γ(R, ⊤)) ⊗ₜ[↑Γ(V, ⊤)] G.target.appTop.hom a) =
        (1 : ↑Γ(R, ⊤)) ⊗ₜ[↑Γ(V, ⊤)] G.target.appTop.hom a := by
    intro a
    apply e.injective
    rw [hcomm, he 1 (G.target.appTop.hom a), map_one, map_one, one_mul]
    exact hTargetSnd a
  exact ⟨{ φRing with map_smul' := hsmul }, fun x y => map_mul φRing x y, hfixA, hcomm⟩

end HodgeAtoms.Stack
