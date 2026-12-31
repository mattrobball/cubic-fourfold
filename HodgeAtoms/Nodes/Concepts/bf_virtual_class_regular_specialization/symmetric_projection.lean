module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import StacksFrontier.RingTheory.Smooth.SymmetricAlgebra
import StacksFrontier.RingTheory.TensorAlgebra.Localization
import StacksFrontier.RingTheory.Etale.FilteredColimit.Basic

public section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace HodgeAtoms.Stack

/-- Projection from the symmetric algebra of a finite projective module
is smooth with geometrically integral fibres, including at rank zero. -/
theorem regularSpecialization_symmetricProjection (R D : Type)
    [CommRing R] [AddCommGroup D] [Module R D] [Module.Finite R D] [Module.Projective R D] :
    let p := Spec.map (CommRingCat.ofHom (algebraMap R (SymmetricAlgebra R D)))
    Smooth p ∧ GeometricallyIntegral p := by
  intro p
  constructor
  · exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
      (RingHom.smooth_algebraMap.mpr ((Stacks.symmetricAlgebra_smooth_iff_finite_projective R D).mpr
        ⟨inferInstance, inferInstance⟩))
  · constructor
    intro K hK y Z f g sq
    let a := Spec.preimage y
    let := a.hom.toAlgebra
    obtain ⟨e, _⟩ := Stacks.SymmetricAlgebra.exists_algEquiv_baseChange R K D
    have pb := isPullback_SpecMap_of_isPushout _ _ _ _
      (Stacks.isPushout_of_algEquiv_tensorProduct R K (SymmetricAlgebra R D)
        (SymmetricAlgebra K (K ⊗[R] D)) e)
    have ey : Spec.map (CommRingCat.ofHom (algebraMap R K)) = y := Spec.map_preimage y
    rw [ey] at pb
    let j := sq.isoPullback ≪≫ pb.flip.isoPullback.symm
    have : Nonempty Z := ⟨j.inv (Classical.arbitrary _)⟩
    exact isIntegral_of_isOpenImmersion j.hom

end HodgeAtoms.Stack
