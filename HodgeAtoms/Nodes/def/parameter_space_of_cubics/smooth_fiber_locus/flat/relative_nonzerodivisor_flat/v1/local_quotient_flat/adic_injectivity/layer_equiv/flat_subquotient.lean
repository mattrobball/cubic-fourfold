module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Quotient

/-! # Flat base change of an ideal subquotient -/

public section

open scoped TensorProduct
open TensorProduct

namespace HodgeAtoms

/-- Flat base change identifies the quotient of nested ideals with the quotient of their
extensions, with the prescribed formula on pure tensors. -/
@[blueprint "def.parameter_space_of_cubics.smooth_fiber_locus.flat.relative_nonzerodivisor_flat.v1.local_quotient_flat.adic_injectivity.layer_equiv.flat_subquotient"]
theorem exists_flatIdealSubquotientEquiv
    {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) :
    letI : Algebra A B := φ.toAlgebra
    Module.Flat A B → (I L : Ideal A) → L ≤ I →
      ∃ e : B ⊗[A] (I ⧸ Submodule.comap I.subtype L) ≃ₗ[B]
          (I.map φ) ⧸ Submodule.comap (I.map φ).subtype (L.map φ),
        ∀ (b : B) (a : I), e (b ⊗ₜ[A] Submodule.Quotient.mk a) =
          Submodule.Quotient.mk
            (⟨b * φ a, (I.map φ).mul_mem_left b (Ideal.mem_map_of_mem φ a.property)⟩ :
              I.map φ) := by
  let : Algebra A B := φ.toAlgebra
  intro hflat I L hLI
  let : Module.Flat A B := hflat
  let IB := I.map φ
  let K : Submodule A I := Submodule.comap I.subtype L
  let Q : Submodule B IB := Submodule.comap IB.subtype (L.map φ)
  let F : B ⊗[A] I →ₗ[B] B :=
    (AlgebraTensorModule.rid A B B).toLinearMap.comp
      (AlgebraTensorModule.lTensor B B I.subtype)
  have hF_tmul (b : B) (a : I) : F (b ⊗ₜ[A] a) = b * φ a := by
    simp [F, Algebra.smul_def, RingHom.algebraMap_toAlgebra, mul_comm]
  have hF_range : F.range = IB := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      induction x with
      | tmul b a =>
        rw [hF_tmul]
        exact IB.mul_mem_left b (Ideal.mem_map_of_mem φ a.property)
      | add x y hx hy => simpa only [map_add] using IB.add_mem hx hy
    · apply Ideal.map_le_iff_le_comap.mpr
      intro a ha
      exact ⟨1 ⊗ₜ[A] (⟨a, ha⟩ : I), by simp [hF_tmul]⟩
  have hF_inj : Function.Injective F :=
    (AlgebraTensorModule.rid A B B).injective.comp
      (Module.Flat.lTensor_preserves_injective_linearMap I.subtype I.subtype_injective)
  let e : B ⊗[A] I ≃ₗ[B] IB :=
    (LinearEquiv.ofInjective F hF_inj).trans (LinearEquiv.ofEq F.range IB hF_range)
  have he (x : B ⊗[A] I) : (e x : B) = F x := rfl
  let T : B ⊗[A] K →ₗ[B] B ⊗[A] I := AlgebraTensorModule.lTensor B B K.subtype
  let G : B ⊗[A] K →ₗ[B] B := F.comp T
  have hG_tmul (b : B) (a : K) : G (b ⊗ₜ[A] a) = b * φ a.val.val := by
    change F (b ⊗ₜ[A] a.val) = _
    exact hF_tmul b a.val
  have hG_range : G.range = L.map φ := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      induction x with
      | tmul b a =>
        rw [hG_tmul]
        exact (L.map φ).mul_mem_left b (Ideal.mem_map_of_mem φ a.property)
      | add x y hx hy => simpa only [map_add] using (L.map φ).add_mem hx hy
    · apply Ideal.map_le_iff_le_comap.mpr
      intro a ha
      refine ⟨1 ⊗ₜ[A] (⟨⟨a, hLI ha⟩, ha⟩ : K), ?_⟩
      simp [hG_tmul]
  have hmap : T.range.map e.toLinearMap = Q := by
    apply Submodule.map_injective_of_injective IB.subtype_injective
    rw [← Submodule.map_comp]
    have hcomp : IB.subtype.comp e.toLinearMap = F := by
      apply LinearMap.ext
      intro x
      exact he x
    rw [hcomp, ← LinearMap.range_comp]
    change G.range = (Submodule.comap IB.subtype (L.map φ)).map IB.subtype
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr (Ideal.map_mono hLI)]
    exact hG_range
  let q : B ⊗[A] (I ⧸ K) ≃ₗ[B] IB ⧸ Q :=
    (AlgebraTensorModule.tensorQuotientEquiv B A B K).trans
      (Submodule.Quotient.equiv T.range Q e hmap)
  refine ⟨q, ?_⟩
  intro b a
  change Submodule.Quotient.mk (e (b ⊗ₜ[A] a)) = _
  congr 1
  apply Subtype.ext
  exact (he _).trans (hF_tmul b a)

end HodgeAtoms
