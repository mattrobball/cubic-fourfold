module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.rees_polynomial_equiv
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.CoordinateBlowupSmooth
import StacksFrontier.RingTheory.Smoothing.StrictlyStandardParameterPowers

public section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace HodgeAtoms.Stack

/-- A smooth map out of a deformation algebra extends smoothly to its
polynomial presentation with a disjoint family of additional variables. -/
theorem regularSpecialization_reesPolynomialChange
    {R A H σ τ ι : Type} [CommRing R] [CommRing A] [CommRing H] [Finite σ] [Finite τ]
    (e : MvPolynomial σ R ≃+* A) (φ : R →+* H) (sm : Smooth (Spec.map (CommRingCat.ofHom φ)))
    (l : τ ⊕ σ ≃ ι) :
    ∃ u : A →+* MvPolynomial ι H, Smooth (Spec.map (CommRingCat.ofHom u)) ∧
      (∀ r, u (e (C r)) = C (φ r)) ∧ ∀ i, u (e (X i)) = X (l (.inr i)) := by
  let m := MvPolynomial.map (σ := σ) φ
  have hm : Smooth (Spec.map (CommRingCat.ofHom m)) := by
    let _ := φ.toAlgebra
    let _ := m.toAlgebra
    have : Algebra.Smooth R H := RingHom.smooth_algebraMap.mp
      ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp sm)
    apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    exact RingHom.smooth_algebraMap.mpr (Stacks.Smoothing.smooth_mvPolynomial_map R H σ (fun _ => rfl))
  let D := MvPolynomial σ H
  let c : D →+* MvPolynomial τ D := C
  have hc : Smooth (Spec.map (CommRingCat.ofHom c)) :=
    (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr (Stacks.MoreMorphisms.smooth_mvPolynomial_C D τ)
  let E := (sumAlgEquiv H τ σ).symm.trans (renameEquiv H l)
  have he : IsIso (CommRingCat.ofHom e.symm.toRingHom) := e.symm.toCommRingCatIso.isIso_hom
  have hE : IsIso (CommRingCat.ofHom E.toRingEquiv.toRingHom) := E.toRingEquiv.toCommRingCatIso.isIso_hom
  let u := E.toRingEquiv.toRingHom.comp (c.comp (m.comp e.symm.toRingHom))
  refine ⟨u, ?_, ?_, ?_⟩
  · unfold u
    rw [CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, CommRingCat.ofHom_comp,
      Spec.map_comp, Spec.map_comp, Spec.map_comp]
    infer_instance
  · intro r
    simp [u, E, c, D, m]
  · intro i
    simp [u, E, c, D, m]

end HodgeAtoms.Stack
