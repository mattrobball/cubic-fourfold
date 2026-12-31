module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Node.Relative

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Postcomposition with an étale morphism preserves nodal relative curves. -/
theorem atWorstNodal_postcomp_etale {X Y S : Scheme.{u}} {f : X ⟶ Y}
    (hf : AtWorstNodalOfRelativeDimensionOne f) (g : Y ⟶ S) [Etale g] :
    AtWorstNodalOfRelativeDimensionOne (f ≫ g) := by
  have specCase {R A : CommRingCat.{u}} {Z : Scheme.{u}} {p : Z ⟶ Spec A}
      (hp : AtWorstNodalOfRelativeDimensionOne p) (q : Spec A ⟶ Spec R) [Etale q] :
      AtWorstNodalOfRelativeDimensionOne (p ≫ q) := by
    let φ := Spec.preimage q
    have he : Etale (Spec.map φ) := by rw [show Spec.map φ = q from Spec.map_preimage q]; infer_instance
    let : Algebra R A := φ.hom.toAlgebra
    have : Algebra.Etale R A :=
      RingHom.etale_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Etale)).mp he)
    rw [← Spec.map_preimage q]
    exact AtWorstNodalOfRelativeDimensionOne.comp_specAlgebraMap (R := R) (S := A) hp
  have affineCase {Z B T : Scheme.{u}} [IsAffine B] [IsAffine T] {p : Z ⟶ B}
      (hp : AtWorstNodalOfRelativeDimensionOne p) (q : B ⟶ T) [Etale q] :
      AtWorstNodalOfRelativeDimensionOne (p ≫ q) := by
    have hp' := (MorphismProperty.cancel_right_of_respectsIso
      (@AtWorstNodalOfRelativeDimensionOne) p B.isoSpec.hom).mpr hp
    have h := specCase hp' (B.isoSpec.inv ≫ q ≫ T.isoSpec.hom)
    rw [Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc] at h
    exact (MorphismProperty.cancel_right_of_respectsIso
      (@AtWorstNodalOfRelativeDimensionOne) (p ≫ q) T.isoSpec.hom).mp h
  have targetCase {Z B T : Scheme.{u}} [IsAffine T] {p : Z ⟶ B}
      (hp : AtWorstNodalOfRelativeDimensionOne p) (q : B ⟶ T) [Etale q] :
      AtWorstNodalOfRelativeDimensionOne (p ≫ q) := by
    rw [IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @AtWorstNodalOfRelativeDimensionOne)
      _ (p.iSup_preimage_eq_top (iSup_affineOpens_eq_top B))]
    intro V
    rw [← morphismRestrict_ι_assoc]
    exact affineCase (IsZariskiLocalAtTarget.restrict hp V.val) (V.val.ι ≫ q)
  rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @AtWorstNodalOfRelativeDimensionOne)
    _ (iSup_affineOpens_eq_top S)]
  intro U
  rw [morphismRestrict_comp]
  have : Etale (g ∣_ U.val) := MorphismProperty.of_isPullback
    (P := @Etale) (isPullback_morphismRestrict g U.val).flip inferInstance
  exact targetCase (IsZariskiLocalAtTarget.restrict hf _) (g ∣_ U.val)

end HodgeAtoms.Stack
