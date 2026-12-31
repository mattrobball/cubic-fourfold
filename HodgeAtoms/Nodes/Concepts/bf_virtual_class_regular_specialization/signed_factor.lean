module

public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
public import Mathlib.AlgebraicGeometry.AffineScheme

public section

open CategoryTheory AlgebraicGeometry Opposite
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- A point of the stabilized chart factors through the cone precisely
when its signed first coordinates and the auxiliary coordinates lift
through the homomorphism defining the cone. -/
theorem regularSpecialization_signedFactor {R A D B : Type} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup D] [Module R D]
    [CommRing B] [Algebra R B]
    (F : SymmetricAlgebra R (A × D) →ₐ[R] B)
    {S : Scheme.{0}} [Algebra R Γ(S, ⊤)]
    (y : S ⟶ Spec (.of (SymmetricAlgebra R (A × D))))
    (m : A →ₗ[R] Γ(S, ⊤)) :
    let u := ((Scheme.ΓSpecIso (.of (SymmetricAlgebra R (A × D)))).inv ≫ y.appTop).hom
    (∀ r, u (algebraMap R _ r) = algebraMap R Γ(S, ⊤) r) →
    (∀ a, u (SymmetricAlgebra.ι R (A × D) (a, 0)) = -m a) →
    ∃ q : D →ₗ[R] Γ(S, ⊤),
      (∃ h : B →ₐ[R] Γ(S, ⊤), h.comp F = SymmetricAlgebra.lift ((-m).coprod q)) ↔
      ∃ z : S ⟶ Spec (.of B), z ≫ Spec.map (CommRingCat.ofHom F.toRingHom) = y := by
  intro u hu hm
  let C := SymmetricAlgebra R (A × D)
  let U : C →ₐ[R] Γ(S, ⊤) := { u with commutes' := hu }
  let q := (U.toLinearMap.comp (SymmetricAlgebra.ι R (A × D))).comp (LinearMap.inr R A D)
  refine ⟨q, ?_⟩
  have he : SymmetricAlgebra.lift ((-m).coprod q) = U := by
    apply SymmetricAlgebra.algHom_ext
    rw [SymmetricAlgebra.lift_comp_ι]
    apply LinearMap.ext
    rintro ⟨a, d⟩
    rw [show (a,d) = (a,0) + (0,d) by simp, map_add, map_add]
    simp only [LinearMap.comp_apply,
      LinearMap.coprod_apply, map_zero, add_zero, zero_add, LinearMap.neg_apply]
    exact congrArg (· + q d) (hm a).symm
  rw [he]
  have hy : (ΓSpec.adjunction.homEquiv S (op (.of C))).symm y =
      (CommRingCat.ofHom u).op := by
    let f := (ΓSpec.adjunction.homEquiv S (op (.of C))).symm y
    have h := ΓSpecIso_inv_ΓSpec_adjunction_homEquiv f.unop
    rw [Quiver.Hom.op_unop, show ΓSpec.adjunction.homEquiv S (op (.of C)) f = y from
      Equiv.apply_symm_apply _ _] at h
    exact congrArg Quiver.Hom.op h.symm
  let g := CommRingCat.ofHom F.toRingHom
  constructor
  · rintro ⟨h, hh⟩
    refine ⟨ΓSpec.adjunction.homEquiv S (op (.of B)) (CommRingCat.ofHom h.toRingHom).op, ?_⟩
    apply (ΓSpec.adjunction.homEquiv S (op (.of C))).symm.injective
    rw [hy]
    refine (ΓSpec.adjunction.homEquiv_naturality_right_symm
      (ΓSpec.adjunction.homEquiv S (op (.of B)) (CommRingCat.ofHom h.toRingHom).op) g.op).trans ?_
    rw [Equiv.symm_apply_apply]
    exact congrArg (fun k : C →ₐ[R] Γ(S, ⊤) => (CommRingCat.ofHom k.toRingHom).op) hh
  · rintro ⟨z, hz⟩
    let v := ((ΓSpec.adjunction.homEquiv S (op (.of B))).symm z).unop.hom
    have hv : v.comp F.toRingHom = u := by
      rw [← hz] at hy
      exact congrArg (fun f => f.unop.hom)
        ((ΓSpec.adjunction.homEquiv_naturality_right_symm z g.op).symm.trans hy)
    have hr : ∀ r, v (algebraMap R B r) = algebraMap R Γ(S, ⊤) r := by
      intro r
      rw [← F.commutes, ← hu]
      exact DFunLike.congr_fun hv _
    exact ⟨{ v with commutes' := hr }, AlgHom.ext fun x => DFunLike.congr_fun hv x⟩

end HodgeAtoms.Stack
