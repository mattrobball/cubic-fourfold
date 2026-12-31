module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Affine.Map

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

universe u

/-- A linear equivalence of modules induces an isomorphism of their affine projective bundles over
the common base. The inverse of that isomorphism is the affine projective bundle morphism induced
by the equivalence itself, because the projective spectrum is contravariant. -/
@[blueprint "affine_projective_bundle_chart_of_linear_equiv"]
theorem affine_projective_bundle_chart_of_linear_equiv
    {A M N : Type u} [CommRing A]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (e : M ≃ₗ[A] N) :
    ∃ φ : AlgebraicGeometry.affineProjectiveBundle A M ≅
        AlgebraicGeometry.affineProjectiveBundle A N,
      φ.hom ≫ AlgebraicGeometry.affineProjectiveBundle.π A N =
        AlgebraicGeometry.affineProjectiveBundle.π A M ∧
      ∃ hspan : Submodule.span A (Set.range (e.toLinearMap)) = ⊤,
        φ.inv = AlgebraicGeometry.affineProjectiveBundle.map (RingHom.id A)
          (e.toLinearMap : M →ₛₗ[RingHom.id A] N) hspan := by
  have hspan : Submodule.span A (Set.range (e.toLinearMap)) = ⊤ := by
    rw [LinearEquiv.coe_toLinearMap, Set.range_eq_univ.mpr e.surjective, Submodule.span_univ]
  have hspan' : Submodule.span A (Set.range (e.symm.toLinearMap)) = ⊤ := by
    rw [LinearEquiv.coe_toLinearMap, Set.range_eq_univ.mpr e.symm.surjective,
      Submodule.span_univ]
  have hidSpanM : Submodule.span A
      (Set.range (LinearMap.id : M →ₛₗ[RingHom.id A] M)) = ⊤ := by
    have hrange : Set.range ⇑(LinearMap.id : M →ₛₗ[RingHom.id A] M) = Set.univ :=
      Set.eq_univ_of_forall (fun y => ⟨y, rfl⟩)
    rw [hrange, Submodule.span_univ]
  have hidSpanN : Submodule.span A
      (Set.range (LinearMap.id : N →ₛₗ[RingHom.id A] N)) = ⊤ := by
    have hrange : Set.range ⇑(LinearMap.id : N →ₛₗ[RingHom.id A] N) = Set.univ :=
      Set.eq_univ_of_forall (fun y => ⟨y, rfl⟩)
    rw [hrange, Submodule.span_univ]
  let invMap : AlgebraicGeometry.affineProjectiveBundle A N ⟶
      AlgebraicGeometry.affineProjectiveBundle A M :=
    AlgebraicGeometry.affineProjectiveBundle.map (RingHom.id A)
      (e.toLinearMap : M →ₛₗ[RingHom.id A] N) hspan
  let homMap : AlgebraicGeometry.affineProjectiveBundle A M ⟶
      AlgebraicGeometry.affineProjectiveBundle A N :=
    AlgebraicGeometry.affineProjectiveBundle.map (RingHom.id A)
      (e.symm.toLinearMap : N →ₛₗ[RingHom.id A] M) hspan'
  have hid1 : homMap ≫ invMap = 𝟙 _ := by
    have hcomp := AlgebraicGeometry.affineProjectiveBundle.map_eq_comp
      (φ := RingHom.id A) (ψ := RingHom.id A)
      (χ := RingHom.id A) (RingHom.id_comp _).symm
      (e.toLinearMap : M →ₛₗ[RingHom.id A] N)
      (e.symm.toLinearMap : N →ₛₗ[RingHom.id A] M)
      (LinearMap.id : M →ₛₗ[RingHom.id A] M)
      (fun x => by
        simp only [LinearEquiv.coe_toLinearMap, e.symm_apply_apply, LinearMap.id_apply])
      hspan hspan' hidSpanM
    have hid := AlgebraicGeometry.affineProjectiveBundle.map_eq_id
      (φ := RingHom.id A) rfl
      (LinearMap.id : M →ₛₗ[RingHom.id A] M)
      (fun x => rfl) hidSpanM
    rw [← hid, hcomp]
  have hid2 : invMap ≫ homMap = 𝟙 _ := by
    have hcomp := AlgebraicGeometry.affineProjectiveBundle.map_eq_comp
      (φ := RingHom.id A) (ψ := RingHom.id A)
      (χ := RingHom.id A) (RingHom.id_comp _).symm
      (e.symm.toLinearMap : N →ₛₗ[RingHom.id A] M)
      (e.toLinearMap : M →ₛₗ[RingHom.id A] N)
      (LinearMap.id : N →ₛₗ[RingHom.id A] N)
      (fun x => by
        simp only [LinearEquiv.coe_toLinearMap, e.apply_symm_apply, LinearMap.id_apply])
      hspan' hspan hidSpanN
    have hid := AlgebraicGeometry.affineProjectiveBundle.map_eq_id
      (φ := RingHom.id A) rfl
      (LinearMap.id : N →ₛₗ[RingHom.id A] N)
      (fun x => rfl) hidSpanN
    rw [← hid, hcomp]
  refine ⟨⟨homMap, invMap, hid1, hid2⟩, ?_, ⟨hspan, rfl⟩⟩
  have hbase := AlgebraicGeometry.affineProjectiveBundle.map_π (RingHom.id A)
    (e.symm.toLinearMap : N →ₛₗ[RingHom.id A] M) hspan'
  show homMap ≫ AlgebraicGeometry.affineProjectiveBundle.π A N =
    AlgebraicGeometry.affineProjectiveBundle.π A M
  rw [hbase]
  simp

end HodgeAtoms
