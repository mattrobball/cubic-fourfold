module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.symmetric_projection
import TauCeti.LinearAlgebra.SymmetricAlgebra.Prod
import StacksFrontier.RingTheory.Etale.FilteredColimit.Basic

public import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import TauCeti.LinearAlgebra.SymmetricAlgebra.KrullDimension
import StacksFrontier.RingTheory.TensorAlgebra.Localization

public section
open TauCeti TauCeti.AlgebraicGeometry
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace HodgeAtoms.Stack

/-- The signed chart projection is a base change of the symmetric algebra
of the auxiliary module. -/
theorem regularSpecialization_stableDimension {R A D S : Type} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup D] [Module R D]
    [Module.Finite R D] [Module.Projective R D] [CommRing S] [Algebra R S]
    (e : SymmetricAlgebra R A ≃ₐ[R] S) (r : ℕ)
    (hr : ∀ x : PrimeSpectrum R, Module.rankAtStalk D x = r) :
    let g := (SymmetricAlgebra.lift ((SymmetricAlgebra.ι R (A × D)).comp
      (LinearMap.inl R A D))).comp e.symm.toAlgHom
    let p := Spec.map (CommRingCat.ofHom g.toRingHom)
    PureRelativeDimension r p := by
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
  obtain ⟨hs, _⟩ := regularSpecialization_symmetricProjection R D
  let v := Spec.map (CommRingCat.ofHom (algebraMap R U))
  have hv : PureRelativeDimension r v := by
    have hf (x : Spec (.of R)) :
        topologicalKrullDim (v.fiber x) = r ∧ IsPureDimensional r (v.fiber x) := by
      let K := (Spec (.of R)).residueField x
      let y := (Spec (.of R)).fromSpecResidueField x
      let a := Spec.preimage y
      let := a.hom.toAlgebra
      obtain ⟨eK, _⟩ := Stacks.SymmetricAlgebra.exists_algEquiv_baseChange R K D
      have sq := isPullback_SpecMap_of_isPushout _ _ _ _
        (Stacks.isPushout_of_algEquiv_tensorProduct R K (SymmetricAlgebra R D)
          (SymmetricAlgebra K (K ⊗[R] D)) eK)
      have ey : Spec.map (CommRingCat.ofHom (algebraMap R K)) = y := Spec.map_preimage y
      rw [ey] at sq
      let j : Spec (.of (SymmetricAlgebra K (K ⊗[R] D))) ≅ v.fiber x := sq.flip.isoPullback
      have hdim : topologicalKrullDim (PrimeSpectrum (SymmetricAlgebra K (K ⊗[R] D))) = r := by
        rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
          TauCeti.SymmetricAlgebra.ringKrullDim_eq_finrank]
        have h := Module.rankAtStalk_baseChange (R := R) (M := D) (Classical.arbitrary (PrimeSpectrum K))
        rw [Module.rankAtStalk_eq_finrank_of_free, hr] at h
        exact congrArg Nat.cast h
      exact ⟨j.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq.symm.trans hdim,
        (isPureDimensional_iff_topologicalKrullDim_eq.mpr hdim).homeomorph j.hom.homeomorph⟩
    exact (pureRelativeDimension_iff_relativeDimensionLE_and_isPureDimensional_fiber v).mpr
      ⟨⟨fun x => (hf x).1.le⟩, fun x => (hf x).2⟩
  exact PureRelativeDimension.of_isPullback pb.flip

end HodgeAtoms.Stack
