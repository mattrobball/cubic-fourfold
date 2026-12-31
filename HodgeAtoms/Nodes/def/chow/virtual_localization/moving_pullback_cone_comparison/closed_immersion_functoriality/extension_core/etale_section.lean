module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import StacksFrontier.RingTheory.Etale.LiftSmoothMap
import StacksFrontier.Deformation.Artin.FormalObject.TruncationPullback

public section
open CategoryTheory AlgebraicGeometry
namespace HodgeAtoms.Stack

/-- A section of a smooth affine morphism over a closed centre lifts over an affine
étale neighbourhood inducing an isomorphism over the whole centre. -/
theorem coneSpecialization_etaleSection {A B : CommRingCat.{0}} {Z : Scheme.{0}}
    (i : Z ⟶ Spec A) [IsClosedImmersion i] (r : Spec B ⟶ Spec A) [Smooth r]
    (v : Z ⟶ Spec B) (hv : v ≫ r = i) :
    ∃ (T : CommRingCat.{0}) (f : Spec T ⟶ Spec A) (_ : Etale f)
      (h : Spec T ⟶ Spec B) (w : Z ⟶ Spec T),
      h ≫ r = f ∧ w ≫ h = v ∧ IsPullback w (𝟙 Z) f i := by
  obtain ⟨I, e, he⟩ := IsClosedImmersion.Spec_iff.mp (inferInstance : IsClosedImmersion i)
  let a := Spec.preimage r
  let b := Spec.preimage (e.inv ≫ v)
  have hb : a ≫ b = CommRingCat.ofHom (Ideal.Quotient.mk I) := by
    apply Spec.map_injective
    unfold a b
    rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage, Category.assoc, hv, he,
      Iso.inv_hom_id_assoc]
  let := a.hom.toAlgebra
  have hs : Algebra.Smooth A B := by
    apply RingHom.smooth_algebraMap.mp
    change a.hom.Smooth
    apply (HasRingHomProperty.Spec_iff (P := @Smooth) (φ := a)).mp
    unfold a
    rwa [Spec.map_preimage]
  let u : B →ₐ[A] A ⧸ I :=
    { b.hom with commutes' := fun x => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hb) x }
  obtain ⟨T, ct, alg, et, bij, g, eq⟩ := Stacks.exists_etale_lift_of_smooth I u
  let f := Spec.map (CommRingCat.ofHom (algebraMap A T))
  let h := Spec.map (CommRingCat.ofHom g.toRingHom)
  let J := I.map (algebraMap A T)
  let q := Ideal.quotientMap J (algebraMap A T) Ideal.le_comap_map
  let l := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))
  let E := Scheme.Spec.mapIso (RingEquiv.ofBijective q bij).toCommRingCatIso.op
  let t := E ≪≫ e.symm
  have sq : IsPullback l E.hom f (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) :=
    isPullback_SpecMap_of_isPushout _ _ _ _ (Stacks.CommRingCat.isPushout_quotientMap I J rfl)
  have hl : l ≫ h = t.hom ≫ v := by
    change l ≫ h = (Spec.map (CommRingCat.ofHom q) ≫ e.inv) ≫ v
    rw [Category.assoc, ← show Spec.map b = e.inv ≫ v from Spec.map_preimage _]
    unfold l h
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext eq.symm)
  refine ⟨.of T, f, (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
    (RingHom.etale_algebraMap.mpr et), h, t.inv ≫ l, ?_, ?_, ?_⟩
  · rw [← show Spec.map a = r from Spec.map_preimage _]
    unfold h f
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext g.commutes))
  · rw [Category.assoc, hl, Iso.inv_hom_id_assoc]
  · exact sq.of_iso t (Iso.refl _) e.symm (Iso.refl _) (by simp) (by simp [t])
      (by simp) (by simp [he])

end HodgeAtoms.Stack
