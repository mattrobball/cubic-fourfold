module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- Global sections of the smooth affine ambient scheme, with the algebra
structure induced by the specified map to the field spectrum. -/
theorem coneSpecialization_ambientRing (P : Scheme.{0}) [IsAffine P]
    [AlgebraicGeometry.IsIntegral P] {k : Type} [Field k] (s : P ⟶ Spec (.of k))
    (d : ℕ) [SmoothOfRelativeDimension d s] :
    let R := Γ(P, ⊤)
    ∃ (_ : Algebra k R), (∀ x, algebraMap k R x = s.appTop ((Scheme.ΓSpecIso (.of k)).inv x)) ∧
      Algebra.Smooth k R ∧ Algebra.FiniteType k R ∧
      SmoothOfRelativeDimension d (Spec.map (CommRingCat.ofHom (algebraMap k R))) ∧
      TauCeti.IsPureDimensional d (PrimeSpectrum R) := by
  let R := Γ(P, ⊤)
  let a : k →+* R := s.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom
  let : Algebra k R := a.toAlgebra
  let f := CommRingCat.ofHom (algebraMap k R)
  have hf : Spec.map f = P.isoSpec.inv ≫ s := by
    change Spec.map ((Scheme.ΓSpecIso (.of k)).inv ≫ s.appTop) = _
    rw [Spec.map_comp, ← Scheme.isoSpec_Spec_inv, Scheme.isoSpec_inv_naturality]
  have hd : SmoothOfRelativeDimension d (Spec.map f) := by
    rw [hf]
    have h0 : SmoothOfRelativeDimension 0 P.isoSpec.inv :=
      (Etale.iff_smoothOfRelativeDimension_zero _).mp inferInstance
    simpa only [zero_add] using
      (inferInstance : SmoothOfRelativeDimension (0 + d) (P.isoSpec.inv ≫ s))
  obtain ⟨hs,hp⟩ := (smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension _).mp hd
  have hsm : Algebra.Smooth k R :=
    RingHom.smooth_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp hs)
  exact ⟨inferInstance, fun _ => rfl, hsm, inferInstance, hd,
    ((pureRelativeDimension_iff_of_field (K := k) (Spec.map f)).mp hp).2⟩

end HodgeAtoms.Stack
