module

public import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- Properness of a map to a representable presheaf is invariant under an isomorphism of the
source over the target: if `e : A₁ ≅ A₂` and `e ≫ q₂ = q₁`, then `q₁` is proper iff `q₂` is. -/
theorem isProperHom_iff_of_iso {A₁ A₂ : SchemePresheaf.{u}} {T : Scheme.{u}}
    {q₁ : A₁ ⟶ yoneda.obj T} {q₂ : A₂ ⟶ yoneda.obj T}
    (e : A₁ ≅ A₂) (he : e.hom ≫ q₂ = q₁) : IsProperHom q₁ ↔ IsProperHom q₂ := by
  have he_inv : e.inv ≫ q₁ = q₂ := by rw [← he]; simp
  have hsome : HoldsViaSome @LocallyOfFiniteType q₁ ↔ HoldsViaSome @LocallyOfFiniteType q₂ := by
    constructor
    · rintro ⟨π, hπ⟩
      refine ⟨⟨π.U, π.a ≫ e.hom, π.isEtaleAtlas.comp_iso e⟩, ?_⟩
      simpa [Category.assoc, he] using hπ
    · rintro ⟨π, hπ⟩
      refine ⟨⟨π.U, π.a ≫ e.inv, π.isEtaleAtlas.comp_iso e.symm⟩, ?_⟩
      simpa [Category.assoc, he_inv] using hπ
  have hsep : IsSeparatedHom q₁ ↔ IsSeparatedHom q₂ := by
    unfold IsSeparatedHom
    let pbIso : pullback q₁ q₁ ≅ pullback q₂ q₂ := asIso
      (pullback.map q₁ q₁ q₂ q₂ e.hom e.hom (𝟙 _) (by simpa using he.symm)
        (by simpa using he.symm))
    have hdiag : e.hom ≫ pullback.diagonal q₂ = pullback.diagonal q₁ ≫ pbIso.hom := by
      apply pullback.hom_ext <;> simp [pbIso, pullback.map]
    have : (MorphismProperty.presheaf @IsClosedImmersion).RespectsIso :=
      MorphismProperty.relative_respectsIso (P := @IsClosedImmersion) (F := yoneda)
    exact MorphismProperty.arrow_mk_iso_iff
      (P := MorphismProperty.presheaf @IsClosedImmersion) (Arrow.isoMk e pbIso hdiag)
  have hqc : IsQuasiCompactHom q₁ ↔ IsQuasiCompactHom q₂ := by
    unfold IsQuasiCompactHom
    constructor
    · intro h V hV s
      let pbIso : pullback q₁ (yoneda.map s) ≅ pullback q₂ (yoneda.map s) := asIso
        (pullback.map q₁ (yoneda.map s) q₂ (yoneda.map s) e.hom (𝟙 _) (𝟙 _)
          (by simpa using he.symm) (by simp))
      exact @Homeomorph.compactSpace _ _ _ _ (h V hV s)
        (pointsMap_isHomeomorph pbIso.hom).homeomorph
    · intro h V hV s
      let pbIso : pullback q₁ (yoneda.map s) ≅ pullback q₂ (yoneda.map s) := asIso
        (pullback.map q₁ (yoneda.map s) q₂ (yoneda.map s) e.hom (𝟙 _) (𝟙 _)
          (by simpa using he.symm) (by simp))
      exact @Homeomorph.compactSpace _ _ _ _ (h V hV s)
        (pointsMap_isHomeomorph pbIso.hom).homeomorph.symm
  have huc : IsUniversallyClosedHom q₁ ↔ IsUniversallyClosedHom q₂ := by
    unfold IsUniversallyClosedHom
    constructor
    · intro h T' s
      let pbIso : pullback q₂ (yoneda.map s) ≅ pullback q₁ (yoneda.map s) := asIso
        (pullback.map q₂ (yoneda.map s) q₁ (yoneda.map s) e.inv (𝟙 _) (𝟙 _)
          (by simpa using he_inv.symm) (by simp))
      have hcomp : Points.map (pullback.snd q₁ (yoneda.map s)) ∘ Points.map pbIso.hom =
          Points.map (pullback.snd q₂ (yoneda.map s)) := by
        funext x
        change Points.map (pullback.snd q₁ (yoneda.map s)) (Points.map pbIso.hom x) = _
        rw [← pointsMap_comp]
        simp [pbIso, pullback.map]
      rw [← hcomp]
      exact (h T' s).comp (pointsMap_isHomeomorph pbIso.hom).homeomorph.isClosedMap
    · intro h T' s
      let pbIso : pullback q₁ (yoneda.map s) ≅ pullback q₂ (yoneda.map s) := asIso
        (pullback.map q₁ (yoneda.map s) q₂ (yoneda.map s) e.hom (𝟙 _) (𝟙 _)
          (by simpa using he.symm) (by simp))
      have hcomp : Points.map (pullback.snd q₂ (yoneda.map s)) ∘ Points.map pbIso.hom =
          Points.map (pullback.snd q₁ (yoneda.map s)) := by
        funext x
        change Points.map (pullback.snd q₂ (yoneda.map s)) (Points.map pbIso.hom x) = _
        rw [← pointsMap_comp]
        simp [pbIso, pullback.map]
      rw [← hcomp]
      exact (h T' s).comp (pointsMap_isHomeomorph pbIso.hom).homeomorph.isClosedMap
  unfold IsProperHom
  rw [hsep, hqc, hsome, huc]

end HodgeAtoms.Stack
