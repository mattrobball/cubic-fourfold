module

public import Mathlib.RingTheory.RingHom.Flat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.normal_cone_functorial_map.graded_flat_base_change

public section
open TensorProduct

namespace HodgeAtoms.Stack

/-- On a flat ambient refinement, any cone point with a compatible lift
of its base point lifts to the refined cone. -/
theorem regularSpecialization_flatGradedPoint
    {A A₁ M : Type} [CommRing A] [CommRing A₁] [CommRing M] [Algebra A₁ M]
    (I : Ideal A) (J₁ : Ideal A₁) (f : A →+* A₁) (hf : f.Flat)
    (hJ : J₁ = I.map f) (hIJ₁ : I ≤ J₁.comap f)
    (ν : I.AssociatedGraded →+* M)
    (hν : ∀ a, ν (algebraMap A I.AssociatedGraded a) = algebraMap A₁ M (f a)) :
    ∃ v : J₁.AssociatedGraded →ₐ[A₁] M,
      ∀ z, v (Ideal.AssociatedGraded.map f hIJ₁ z) = ν z := by
  let := f.toAlgebra
  have : Module.Flat A A₁ := hf
  let _ : Algebra (A ⧸ I) (A₁ ⧸ J₁) := (Ideal.quotientMap J₁ f hIJ₁).toAlgebra
  have : IsScalarTower A (A ⧸ I) (A₁ ⧸ J₁) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : Algebra (A ⧸ I) J₁.AssociatedGraded :=
    @RingHom.toAlgebra (A ⧸ I) J₁.AssociatedGraded _ _
      ((algebraMap (A₁ ⧸ J₁) J₁.AssociatedGraded).comp (algebraMap (A ⧸ I) (A₁ ⧸ J₁)))
  have : IsScalarTower (A ⧸ I) (A₁ ⧸ J₁) J₁.AssociatedGraded :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : CommRing (I.AssociatedGraded ⊗[A ⧸ I] (A₁ ⧸ J₁)) :=
    Algebra.TensorProduct.instCommRing (R := A ⧸ I) (A := I.AssociatedGraded) (B := A₁ ⧸ J₁)
  let γ₁ : I.AssociatedGraded →ₐ[A ⧸ I] J₁.AssociatedGraded :=
    { Ideal.AssociatedGraded.map f hIJ₁ with
      commutes' := fun r => by
        obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective r
        show Ideal.AssociatedGraded.map f hIJ₁
            (algebraMap (A ⧸ I) I.AssociatedGraded (Ideal.Quotient.mk I c)) =
          algebraMap (A₁ ⧸ J₁) J₁.AssociatedGraded (Ideal.Quotient.mk J₁ (f c))
        rw [Ideal.AssociatedGraded.algebraMap_quotient_mk,
          Ideal.AssociatedGraded.algebraMap_quotient_mk,
          Ideal.AssociatedGraded.map_algebraMap] }
  let γ : I.AssociatedGraded ⊗[A ⧸ I] (A₁ ⧸ J₁) →ₐ[A ⧸ I] J₁.AssociatedGraded :=
    Algebra.TensorProduct.lift γ₁ (IsScalarTower.toAlgHom (A ⧸ I) (A₁ ⧸ J₁) J₁.AssociatedGraded)
      (fun x y => mul_comm (γ₁ x) _)
  have hγ₁ : ∀ x, γ (x ⊗ₜ 1) = Ideal.AssociatedGraded.map f hIJ₁ x := by
    intro x
    exact (Algebra.TensorProduct.lift_tmul _ _ _ x 1).trans
      ((congrArg (γ₁ x * ·) (map_one _)).trans (mul_one _))
  have hγ₂ : ∀ d, γ (1 ⊗ₜ d) = algebraMap (A₁ ⧸ J₁) J₁.AssociatedGraded d := by
    intro d
    exact (Algebra.TensorProduct.lift_tmul _ _ _ 1 d).trans
      ((congrArg (· * IsScalarTower.toAlgHom (A ⧸ I) (A₁ ⧸ J₁) J₁.AssociatedGraded d)
        (map_one γ₁)).trans (one_mul _))
  have hγ : Function.Bijective γ :=
    SmoothAmbientConeGeometry.flat_associatedGraded_bijective (A := A) (S := A₁) I J₁ hJ hIJ₁ γ.toRingHom hγ₁ hγ₂
  have hk : J₁ ≤ RingHom.ker (algebraMap A₁ M) := by
    rw [hJ, Ideal.map_le_iff_le_comap]
    intro a ha
    change algebraMap A₁ M (f a) = 0
    rw [← hν, ← Ideal.AssociatedGraded.algebraMap_quotient_mk,
      Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero, map_zero]
  let b := Ideal.Quotient.lift J₁ (algebraMap A₁ M) hk
  let _ : Algebra (A ⧸ I) M := (b.comp (algebraMap (A ⧸ I) (A₁ ⧸ J₁))).toAlgebra
  let r : (A₁ ⧸ J₁) →ₐ[A ⧸ I] M := { b with commutes' := fun _ => rfl }
  let l : I.AssociatedGraded →ₐ[A ⧸ I] M := { ν with
    commutes' := fun a => by
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective a
      rw [Ideal.AssociatedGraded.algebraMap_quotient_mk]
      exact hν c }
  let t := Algebra.TensorProduct.productMap l r
  let e := AlgEquiv.ofBijective γ hγ
  let v := t.comp e.symm.toAlgHom
  have hv (x) : v (γ x) = t x := by
    change t (e.symm (e x)) = t x
    rw [e.symm_apply_apply]
  have hv₁ (a : A₁) : v (algebraMap A₁ J₁.AssociatedGraded a) = algebraMap A₁ M a := by
    rw [← Ideal.AssociatedGraded.algebraMap_quotient_mk, ← hγ₂, hv,
      Algebra.TensorProduct.productMap_apply_tmul, map_one, one_mul]
    rfl
  refine ⟨{ v.toRingHom with commutes' := hv₁ }, fun z => ?_⟩
  change v (Ideal.AssociatedGraded.map f hIJ₁ z) = ν z
  rw [← hγ₁, hv, Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one]
  rfl

end HodgeAtoms.Stack
