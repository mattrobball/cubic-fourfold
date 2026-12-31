module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.symmetric_projection
import TauCeti.LinearAlgebra.SymmetricAlgebra.Prod
import StacksFrontier.RingTheory.Etale.FilteredColimit.Basic

public section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace HodgeAtoms.Stack

/-- The signed chart projection is a base change of the symmetric algebra
of the auxiliary module. -/
theorem regularSpecialization_stableProjection {R A D S : Type} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup D] [Module R D]
    [Module.Finite R D] [Module.Projective R D] [CommRing S] [Algebra R S]
    (e : SymmetricAlgebra R A ≃ₐ[R] S) :
    let g := (SymmetricAlgebra.lift ((SymmetricAlgebra.ι R (A × D)).comp
      (LinearMap.inl R A D))).comp e.symm.toAlgHom
    let p := Spec.map (CommRingCat.ofHom g.toRingHom)
    Smooth p ∧ g.toRingHom.Flat ∧ GeometricallyIntegral p := by
  intro g p
  let T := SymmetricAlgebra R (A × D)
  let U := SymmetricAlgebra R D
  let E : T ≃ₐ[R] S ⊗[R] U := (SymmetricAlgebra.prodEquiv R A D).trans
    (Algebra.TensorProduct.congr e (AlgEquiv.refl : U ≃ₐ[R] U))
  have h : E.toAlgHom.comp g = (Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] U) := by
    have aux : E.toAlgHom.comp (SymmetricAlgebra.lift ((SymmetricAlgebra.ι R (A × D)).comp
        (LinearMap.inl R A D))) = Algebra.TensorProduct.includeLeft.comp e.toAlgHom := by
      apply SymmetricAlgebra.algHom_ext
      ext a
      change E (SymmetricAlgebra.lift _ (SymmetricAlgebra.ι R A a)) = _
      rw [SymmetricAlgebra.lift_ι_apply]
      change (Algebra.TensorProduct.congr e (AlgEquiv.refl : U ≃ₐ[R] U))
        (SymmetricAlgebra.prodEquiv R A D (SymmetricAlgebra.ι R (A × D) (a, 0))) = _
      rw [SymmetricAlgebra.prodEquiv_ι]
      simp
    ext s
    obtain ⟨a, rfl⟩ := e.surjective s
    simp only [g, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply]
    exact DFunLike.congr_fun aux a
  let := g.toRingHom.toAlgebra
  let E' : T ≃ₐ[S] S ⊗[R] U := { E.toRingEquiv with
    map_smul' := by
      intro s t
      change E (s • t) = s • E t
      rw [Algebra.smul_def, map_mul]
      exact (congrArg (· * E t) (show E (g s) = algebraMap S (S ⊗[R] U) s from
        DFunLike.congr_fun h s)).trans (Algebra.smul_def s (E t)).symm }
  have pb := isPullback_SpecMap_of_isPushout _ _ _ _
    (Stacks.isPushout_of_algEquiv_tensorProduct R S U T E')
  obtain ⟨hs, hi⟩ := regularSpecialization_symmetricProjection R D
  have hp : Smooth p := MorphismProperty.of_isPullback pb.flip hs
  exact ⟨hp, Flat.SpecMap_iff.mp (inferInstance : Flat p), MorphismProperty.of_isPullback pb.flip hi⟩

end HodgeAtoms.Stack
