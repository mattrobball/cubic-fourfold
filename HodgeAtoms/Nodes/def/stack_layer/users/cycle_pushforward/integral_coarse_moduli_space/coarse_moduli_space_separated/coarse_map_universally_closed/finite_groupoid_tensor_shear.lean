module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.groupoid.AffineSchemeGroupoid
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_groupoid_shear_sigma
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_groupoid_shear_section_iso
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_groupoid_shear_tau
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_groupoid_shear_phi

public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped TensorProduct

namespace HodgeAtoms.Stack

universe u

/-- Inversion and composition of an affine scheme groupoid give the shear equivalence on the
tensor square of its arrow algebra, with the tensor-square map identified by its groupoid formula. -/
@[blueprint "finite_groupoid_tensor_shear"]
theorem finite_groupoid_tensor_shear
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
    ∃ (σ : B ≃+* B),
      (∀ b : B, σ b = G.inverse.appTop.hom b) ∧
      (∀ a : A, σ (algebraMap A B a) = G.target.appTop.hom a) ∧
      (∀ a : A, σ (G.target.appTop.hom a) = algebraMap A B a) ∧
      letI : RingHomInvPair (σ : B →+* B) (σ.symm : B →+* B) :=
        RingHomInvPair.of_ringEquiv σ
      letI : RingHomInvPair (σ.symm : B →+* B) (σ : B →+* B) :=
        RingHomInvPair.of_ringEquiv_symm σ
      ∃ (φ : B ⊗[A] B ≃ₛₗ[(σ : B →+* B)] B ⊗[A] B),
        (∀ x y, φ (x * y) = φ x * φ y) ∧
        ((∀ a : A, φ ((1 : B) ⊗ₜ[A] G.target.appTop.hom a) =
            (1 : B) ⊗ₜ[A] G.target.appTop.hom a) ∧
          (∀ a : A, σ (G.target.appTop.hom a) = algebraMap A B a) ∧
          ∃ (e : B ⊗[A] B ≃+* Γ(P, ⊤)),
            (∀ x y, e (x ⊗ₜ[A] y) =
              (pullback.fst G.target G.source).appTop.hom (σ x) *
                (pullback.snd G.target G.source).appTop.hom y) ∧
            IsIso τ ∧
            τ ≫ pullback.snd G.target G.source ≫ G.target =
              pullback.snd G.target G.source ≫ G.target ∧
            ∀ z, e (φ z) = τ.appTop.hom (e z)) := by
  obtain ⟨σ, hσb, hσs, hσt⟩ := finite_groupoid_shear_sigma G
  obtain ⟨e, he⟩ := finite_groupoid_shear_section_iso G σ hσb
  obtain ⟨hIso, hfix⟩ := finite_groupoid_shear_tau G
  obtain ⟨φ, hmul, hfix2, hcomm⟩ :=
    finite_groupoid_shear_phi G σ hσb hσs hσt e he hIso
  exact ⟨σ, hσb, hσs, hσt,
    ⟨φ, hmul, hfix2, hσt, ⟨e, he, hIso, hfix, hcomm⟩⟩⟩

end HodgeAtoms.Stack
