module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import TauCeti.AlgebraicGeometry.Descent.MorphismProperty
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.FiniteInertiaOfSeparated

universe u

/-- If a global scheme representative restricts over every affine open to a finite scheme
representative, then its map to the base is finite. -/
@[blueprint "finite_inertia_of_separated.finite_scheme_of_affine_local_finite_scheme.finite"]
theorem finite_scheme_of_affine_local_finite_scheme_finite
    {E : Scheme.{u}} {F : SchemePresheaf.{u}}
    (q : F ⟶ yoneda.obj E) {Z : Scheme.{u}} (f : Z ⟶ E)
    (iso : yoneda.obj Z ≅ F) (hCompat : iso.hom ≫ q = yoneda.map f)
    (hLoc : ∀ (U : E.Opens) (hU : IsAffineOpen U),
      ∃ (Z' : Scheme.{u}) (f' : Z' ⟶ U)
        (iso' : yoneda.obj Z' ≅ pullback q (yoneda.map (Scheme.Opens.ι U))),
        IsFinite f' ∧
          iso'.hom ≫ pullback.snd q (yoneda.map (Scheme.Opens.ι U)) = yoneda.map f') :
    IsFinite f := by
  have hAffine (U : E.Opens) (hU : IsAffineOpen U) :
      IsFinite (pullback.snd f (Scheme.Opens.ι U)) := by
    obtain ⟨Z', f', iso', hFinite, hCompat'⟩ := hLoc U hU
    have h₁ : yoneda.map f ≫ 𝟙 _ = iso.hom ≫ q := by
      simpa using hCompat.symm
    have h₂ : yoneda.map U.ι ≫ 𝟙 _ = 𝟙 _ ≫ yoneda.map U.ι := by simp
    let pbMap := pullback.map (yoneda.map f) (yoneda.map U.ι) q (yoneda.map U.ι)
      iso.hom (𝟙 _) (𝟙 _) h₁ h₂
    letI : IsIso pbMap := by dsimp [pbMap]; infer_instance
    let pbIso : yoneda.obj (pullback f U.ι) ≅ pullback q (yoneda.map U.ι) :=
      (preservesLimitIso yoneda (cospan f U.ι)).trans
        ((HasLimit.isoOfNatIso (cospanCompIso yoneda f U.ι)).trans (asIso pbMap))
    let eY : yoneda.obj (pullback f U.ι) ≅ yoneda.obj Z' := pbIso.trans iso'.symm
    let e : pullback f U.ι ≅ Z' := yoneda.preimageIso eY
    have hPullbackSnd :
        pbIso.hom ≫ pullback.snd q (yoneda.map U.ι) =
          yoneda.map (pullback.snd f U.ι) := by
      simp [pbIso, pbMap, pullback.map, Category.assoc, preservesLimitIso_hom_π,
        HasLimit.isoOfNatIso_hom_π]
    have hArrow : e.hom ≫ f' = pullback.snd f U.ι := by
      apply yoneda.map_injective
      calc
        yoneda.map (e.hom ≫ f') = eY.hom ≫ yoneda.map f' := by
          simp [e, Functor.preimageIso_hom]
        _ = pbIso.hom ≫ pullback.snd q (yoneda.map U.ι) := by
          rw [← hCompat']
          simp [eY, Category.assoc]
        _ = yoneda.map (pullback.snd f U.ι) := hPullbackSnd
    let eArrow : Arrow.mk (pullback.snd f U.ι) ≅ Arrow.mk f' :=
      Arrow.isoMk e (Iso.refl U.toScheme) (by simp [hArrow])
    exact (MorphismProperty.arrow_mk_iso_iff (P := @IsFinite) eArrow).mpr hFinite
  have hRestrict (U : E.Opens) (hU : IsAffineOpen U) : IsFinite (f ∣_ U) := by
    let eArrow : Arrow.mk (pullback.snd f U.ι) ≅ Arrow.mk (f ∣_ U) :=
      Arrow.isoMk (pullbackRestrictIsoRestrict f U) (Iso.refl U.toScheme)
        (by simpa using pullbackRestrictIsoRestrict_hom_morphismRestrict f U)
    exact (MorphismProperty.arrow_mk_iso_iff (P := @IsFinite) eArrow).mp
      (hAffine U hU)
  exact AlgebraicGeometry.IsZariskiLocalAtTarget.of_iSup_eq_top
    (P := @IsFinite) (f := f) (fun i => (E.affineCover.f i).opensRange)
    E.affineCover.iSup_opensRange (fun i =>
      hRestrict _ (AlgebraicGeometry.isAffineOpen_opensRange (E.affineCover.f i)))

end HodgeAtoms.Stack.FiniteInertiaOfSeparated
