module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.groupoid.AffineSchemeGroupoid
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_groupoid_inverse_involution

public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped TensorProduct

namespace HodgeAtoms.Stack

universe u

/-- Inversion of an affine scheme groupoid induces a ring automorphism of the arrow algebra
exchanging the source and target maps, so it carries the source-structure algebra action to the
target pullback and back. -/
@[blueprint "finite_groupoid_shear_sigma"]
theorem finite_groupoid_shear_sigma
    {V R : Scheme.{u}} [IsAffine V] [IsAffine R]
    (G : AffineSchemeGroupoid V R) :
    let A := Γ(V, ⊤)
    let B := Γ(R, ⊤)
    letI : Algebra A B := G.source.appTop.hom.toAlgebra
    ∃ (σ : B ≃+* B),
      (∀ b : B, σ b = G.inverse.appTop.hom b) ∧
      (∀ a : A, σ (algebraMap A B a) = G.target.appTop.hom a) ∧
      (∀ a : A, σ (G.target.appTop.hom a) = algebraMap A B a) := by
  dsimp only
  letI : Algebra Γ(V, ⊤) Γ(R, ⊤) := G.source.appTop.hom.toAlgebra
  have hinv : G.inverse ≫ G.inverse = 𝟙 R := finite_groupoid_inverse_involution G
  have hsq : G.inverse.appTop.hom.comp G.inverse.appTop.hom = RingHom.id Γ(R, ⊤) := by
    have h := congrArg (fun f : R ⟶ R => f.appTop.hom) hinv
    simp only [Scheme.Hom.comp_appTop, Scheme.Hom.id_appTop] at h
    exact h
  have hinv_pt : ∀ x : Γ(R, ⊤), G.inverse.appTop.hom (G.inverse.appTop.hom x) = x := by
    intro x
    show (G.inverse.appTop.hom.comp G.inverse.appTop.hom) x = x
    rw [hsq]; rfl
  have hinj : Function.Injective G.inverse.appTop.hom := by
    intro x y hxy
    have h := congrArg G.inverse.appTop.hom hxy
    have e1 : G.inverse.appTop.hom (G.inverse.appTop.hom x) = x := by rw [← RingHom.comp_apply, hsq]; rfl
    have e2 : G.inverse.appTop.hom (G.inverse.appTop.hom y) = y := by rw [← RingHom.comp_apply, hsq]; rfl
    rw [e1, e2] at h
    exact h
  -- unit.appTop ∘ source.appTop = id  (from unit ≫ source = id)
  have hunit_src : ∀ a : Γ(V, ⊤), G.unit.appTop.hom (G.source.appTop.hom a) = a := by
    intro a
    have h := congrArg (fun f : V ⟶ V => f.appTop.hom a) G.unit_source
    simp only [Scheme.Hom.comp_appTop, Scheme.Hom.id_appTop, RingHom.comp_apply,
      RingHom.id_apply] at h
    exact h
  -- unit.appTop ∘ target.appTop = id  (from unit ≫ target = id)
  have hunit_tgt : ∀ a : Γ(V, ⊤), G.unit.appTop.hom (G.target.appTop.hom a) = a := by
    intro a
    have h := congrArg (fun f : V ⟶ V => f.appTop.hom a) G.unit_target
    simp only [Scheme.Hom.comp_appTop, Scheme.Hom.id_appTop, RingHom.comp_apply,
      RingHom.id_apply] at h
    exact h
  have hinv_tgt : ∀ a : Γ(V, ⊤), G.inverse.appTop.hom (G.target.appTop.hom a) = G.source.appTop.hom a := by
    intro a
    have h := congrArg (fun f : R ⟶ V => f.appTop.hom a) G.inverse_target
    simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply] at h
    exact h
  have hinv_src : ∀ a : Γ(V, ⊤), G.inverse.appTop.hom (G.source.appTop.hom a) = G.target.appTop.hom a := by
    intro a
    have h := congrArg (fun f : R ⟶ V => f.appTop.hom a) G.inverse_source
    simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply] at h
    exact h
  refine ⟨{ G.inverse.appTop.hom with
              invFun := G.inverse.appTop.hom
              left_inv := hinv_pt
              right_inv := hinv_pt },
          fun b => rfl, ?_, ?_⟩
  · intro a
    have e2 : algebraMap Γ(V, ⊤) Γ(R, ⊤) a = G.source.appTop.hom a := rfl
    show G.inverse.appTop.hom (algebraMap Γ(V, ⊤) Γ(R, ⊤) a) = G.target.appTop.hom a
    rw [e2]
    exact hinv_src a
  · intro a
    show G.inverse.appTop.hom (G.target.appTop.hom a) = algebraMap Γ(V, ⊤) Γ(R, ⊤) a
    have e2 : algebraMap Γ(V, ⊤) Γ(R, ⊤) a = G.source.appTop.hom a := rfl
    rw [e2]
    exact hinv_tgt a

end HodgeAtoms.Stack
