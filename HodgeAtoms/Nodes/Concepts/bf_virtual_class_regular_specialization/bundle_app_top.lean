module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.stabilized_values
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
public section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace HodgeAtoms.Stack

/-- Global sections of the bundle projection of a tensor point are evaluated
through the right factor and the stabilized cone presentation. -/
theorem regularSpecialization_bundleAppTop {R S T L : Type}
    [CommRing R] [CommRing S] [Algebra R S] [CommRing T] [Field L]
    (I J : Ideal R) (F' : S →ₐ[R] J.AssociatedGraded)
    (E : T →+* J.AssociatedGraded) (F : S →+* T) (ef : F'.toRingHom = E.comp F)
    {X Y : Scheme.{0}} [IsAffine X] [IsAffine Y]
    (ν : Γ(X, ⊤) ≃+* L) (z : (I.AssociatedGraded ⊗[R] J.AssociatedGraded) →+* L)
    (g : Γ(Y, ⊤) →+* S) (φ : X ⟶ Y) :
    letI : CommRing (I.AssociatedGraded ⊗[R] S) := Algebra.TensorProduct.instCommRing (R := R) (A := I.AssociatedGraded) (B := S)
    letI : CommRing (I.AssociatedGraded ⊗[R] J.AssociatedGraded) := Algebra.TensorProduct.instCommRing (R := R) (A := I.AssociatedGraded) (B := J.AssociatedGraded)
    let ι := Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.map
      (AlgHom.id R I.AssociatedGraded) F').toRingHom)
    let j := (X.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom ν.symm.toRingHom)) ≫
      Spec.map (CommRingCat.ofHom z) ≫ ι
    let b := Spec.map (CommRingCat.ofHom (S := I.AssociatedGraded ⊗[R] S)
      (Algebra.TensorProduct.includeRight (R := R) (A := I.AssociatedGraded) (B := S)).toRingHom)
    let u := Spec.map (CommRingCat.ofHom g) ≫ Y.isoSpec.inv
    let y₂ := ν.symm.toRingHom.comp z
    let ρ := y₂.comp ((Algebra.TensorProduct.includeRight (R := R)
      (A := I.AssociatedGraded) (B := J.AssociatedGraded)).toRingHom.comp E)
    φ = j ≫ b ≫ u → ∀ a, φ.appTop a = (ρ.comp F) (g a) := by
  intro ι j b u y₂ ρ h a
  have he : φ.appTop = CommRingCat.ofHom ((ρ.comp F).comp g) := by
    apply Spec.map_injective
    apply (cancel_epi X.isoSpec.hom).mp
    apply (cancel_mono Y.isoSpec.inv).mp
    rw [Category.assoc, show X.isoSpec.hom = X.toSpecΓ from rfl,
      Scheme.toSpecΓ_SpecMap_appTop_isoSpec_inv, h]
    unfold j ι b u
    simp only [Category.assoc, ← Spec.map_comp_assoc]
    congr 2
    apply congrArg Spec.map
    ext x
    change ν.symm (z (Algebra.TensorProduct.map (AlgHom.id R I.AssociatedGraded) F'
      ((1 : I.AssociatedGraded) ⊗ₜ[R] g x))) = ν.symm (z ((1 : I.AssociatedGraded) ⊗ₜ[R] E (F (g x))))
    rw [Algebra.TensorProduct.map_tmul, map_one]
    exact congrArg (fun w => ν.symm (z ((1 : I.AssociatedGraded) ⊗ₜ[R] w)))
      (DFunLike.congr_fun ef (g x))
  exact congrArg (fun q => q a) he
end HodgeAtoms.Stack
