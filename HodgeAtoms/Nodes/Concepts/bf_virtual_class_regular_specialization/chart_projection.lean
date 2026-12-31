module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.stable_projection
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.stable_dimension

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack

/-- Pull back a smooth geometrically integral chart of pure relative
dimension. Affineness of the source implies compactness of the base. -/
theorem regularSpecialization_chartProjection {U V Y : Scheme.{0}} [IsAffine V] [IsAffine Y]
    (g : Y ⟶ V) [Smooth g] [GeometricallyIntegral g] (r : ℕ) [PureRelativeDimension r g]
    {H : Scheme.{0}} (v : H ⟶ V) (q : U ⟶ H) (b : U ⟶ Y)
    (pb : IsPullback q b v g) [IsAffine U] :
    CompactSpace H ∧ Smooth q ∧ GeometricallyIntegral q ∧ PureRelativeDimension r q := by
  have hi : GeometricallyIntegral q :=
    MorphismProperty.of_isPullback pb.flip (inferInstance : GeometricallyIntegral g)
  refine ⟨⟨?_⟩, MorphismProperty.of_isPullback pb.flip (inferInstance : Smooth g), hi,
    PureRelativeDimension.of_isPullback pb.flip⟩
  rw [← Set.image_univ_of_surjective q.surjective]
  exact isCompact_univ.image q.base.hom.continuous

/-- Stabilization by a projective summand has flat coordinate map and smooth
spectrum map. Every affine pullback has the same relative dimension. -/
theorem regularSpecialization_stableChartProjection {R A D : Type} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup D] [Module R D]
    [Module.Finite R D] [Module.Projective R D]
    {Y : Scheme.{0}} [IsAffine Y] [Algebra R Γ(Y, ⊤)]
    (e : SymmetricAlgebra R A ≃ₐ[R] Γ(Y, ⊤)) (r : ℕ)
    (hr : ∀ x : PrimeSpectrum R, Module.rankAtStalk D x = r) :
    let g₁ := (SymmetricAlgebra.lift ((SymmetricAlgebra.ι R (A × D)).comp
      (LinearMap.inl R A D))).comp e.symm.toAlgHom
    let p := Spec.map (CommRingCat.ofHom g₁.toRingHom)
    let g := p ≫ Y.isoSpec.inv
    g₁.toRingHom.Flat ∧ Smooth p ∧ GeometricallyIntegral p ∧ PureRelativeDimension r p ∧
    ∀ {U H : Scheme.{0}} (v : H ⟶ Y) (q : U ⟶ H) (b : U ⟶ Spec (.of (SymmetricAlgebra R (A × D)))),
      IsPullback q b v g → ∀ [IsAffine U],
      CompactSpace H ∧ Smooth q ∧ GeometricallyIntegral q ∧ PureRelativeDimension r q := by
  intro g₁ p g
  obtain ⟨hs,hf,hi⟩ := regularSpecialization_stableProjection (D := D) e
  have hd := regularSpecialization_stableDimension e r hr
  refine ⟨hf,hs,hi,hd,?_⟩
  intro U H v q b pb _
  have sq : IsPullback g (𝟙 _) Y.isoSpec.hom p :=
    IsPullback.of_vert_isIso ⟨by simp [g]⟩
  have : Smooth g := MorphismProperty.of_isPullback sq.flip hs
  have : GeometricallyIntegral g := MorphismProperty.of_isPullback sq.flip hi
  have : PureRelativeDimension r g := PureRelativeDimension.of_isPullback sq.flip
  exact regularSpecialization_chartProjection g r v q b pb

end HodgeAtoms.Stack
