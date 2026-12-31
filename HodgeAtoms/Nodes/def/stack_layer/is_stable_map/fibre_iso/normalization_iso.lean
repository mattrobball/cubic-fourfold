module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Normalization

/-!
# Normalizations of corresponding points under an isomorphism of schemes
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- An isomorphism of schemes `e : X ⟶ Y` carries the normalization of `X` in the residue field of
a point `x` isomorphically onto the normalization of `Y` in the residue field of `e x`,
compatibly with the maps to `X` and `Y`. -/
@[blueprint "def.stack_layer.is_stable_map.fibre_iso.normalization_iso"]
theorem exists_normalization_fromSpecResidueField_iso {X Y : Scheme.{u}} (e : X ⟶ Y) [IsIso e]
    (x : X) :
    ∃ ψ : (X.fromSpecResidueField x).normalization ≅
        (Y.fromSpecResidueField (e x)).normalization,
      ψ.hom ≫ (Y.fromSpecResidueField (e x)).fromNormalization =
        (X.fromSpecResidueField x).fromNormalization ≫ e := by
  set f := X.fromSpecResidueField x
  set f' := Y.fromSpecResidueField (e x)
  set a := Spec.map (e.residueFieldMap x)
  have : IsIso a := inferInstance
  have w : a ≫ f' = f ≫ e := Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField e x
  have H₁ : f = (a ≫ f'.toNormalization) ≫ (f'.fromNormalization ≫ inv e) := by
    simp [reassoc_of% w]
  have H₂ : f' = (inv a ≫ f.toNormalization) ≫ (f.fromNormalization ≫ e) := by
    simp [← w]
  let hom := f.normalizationDesc _ _ H₁
  let inv' := f'.normalizationDesc _ _ H₂
  have hhom : hom ≫ f'.fromNormalization = f.fromNormalization ≫ e := by
    rw [← cancel_mono (inv e)]
    simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    exact f.normalizationDesc_comp _ _ H₁
  have hinv : inv' ≫ f.fromNormalization = f'.fromNormalization ≫ inv e := by
    rw [← cancel_mono e]
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    exact f'.normalizationDesc_comp _ _ H₂
  refine ⟨⟨hom, inv', ?_, ?_⟩, hhom⟩
  · refine Scheme.Hom.normalization.hom_ext _ _ _ f.fromNormalization ?_ ?_ ?_
    · simp [hom, inv']
    · rw [Category.assoc, hinv, reassoc_of% hhom]
      simp
    · simp
  · refine Scheme.Hom.normalization.hom_ext _ _ _ f'.fromNormalization ?_ ?_ ?_
    · simp [hom, inv']
    · rw [Category.assoc, hhom, reassoc_of% hinv]
      simp
    · simp

end HodgeAtoms
