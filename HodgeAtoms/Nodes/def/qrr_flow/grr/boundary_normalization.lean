module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Normalization
import StacksFrontier.AlgebraicGeometry.ResidueFieldClosedImmersion

public noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HodgeAtoms

/-- A closed immersion `i : C ⟶ D` identifies the normalization of `C` in the residue field
of a point `x` with the normalization of `D` in the residue field of `i x`, compatibly
with the normalization maps and with `i`. -/
theorem qrrComponentNormalization {C D : Scheme.{0}} (i : C ⟶ D) [IsClosedImmersion i]
    (x : C) :
  let f := C.fromSpecResidueField x
  let g := D.fromSpecResidueField (i x)
  ∃ e : f.normalization ≅ g.normalization, e.hom ≫ g.fromNormalization = f.fromNormalization ≫ i := by
  show ∃ e : (C.fromSpecResidueField x).normalization ≅
      (D.fromSpecResidueField (i x)).normalization,
    e.hom ≫ (D.fromSpecResidueField (i x)).fromNormalization =
      (C.fromSpecResidueField x).fromNormalization ≫ i
  set f := C.fromSpecResidueField x
  set g := D.fromSpecResidueField (i x)
  set a := Spec.map (i.residueFieldMap x)
  have : IsIso (i.residueFieldMap x) :=
    Stacks.AlgebraicGeometry.residueFieldMap_isIso_of_isClosedImmersion i x
  have : IsIso a := inferInstance
  have w : a ≫ g = f ≫ i := Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField i x
  have Hb : g = (inv a ≫ f) ≫ i := by
    rw [Category.assoc, ← w, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  let b := g.normalizationDesc (inv a ≫ f) i Hb
  have hbcomp : b ≫ i = g.fromNormalization := g.normalizationDesc_comp _ _ Hb
  have hb1 : g.toNormalization ≫ b = inv a ≫ f := g.toNormalization_normalizationDesc _ _ Hb
  have : IsIntegralHom (b ≫ i) := by
    rw [hbcomp]
    infer_instance
  have : IsIntegralHom b := IsIntegralHom.of_comp b i
  have H₁ : f = (a ≫ g.toNormalization) ≫ b := by
    rw [Category.assoc, hb1, ← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
  have H₂ : g = (inv a ≫ f.toNormalization) ≫ (f.fromNormalization ≫ i) := by
    simp [← w]
  let hom := f.normalizationDesc (a ≫ g.toNormalization) b H₁
  let inv' := g.normalizationDesc (inv a ≫ f.toNormalization) (f.fromNormalization ≫ i) H₂
  have hhom : hom ≫ g.fromNormalization = f.fromNormalization ≫ i := by
    rw [← hbcomp, ← Category.assoc]
    exact congrArg (· ≫ i) (f.normalizationDesc_comp _ _ H₁)
  have hinv' : inv' ≫ (f.fromNormalization ≫ i) = g.fromNormalization :=
    g.normalizationDesc_comp _ _ H₂
  refine ⟨⟨hom, inv', ?_, ?_⟩, hhom⟩
  · refine Scheme.Hom.normalization.hom_ext _ _ _ f.fromNormalization ?_ ?_ ?_
    · simp [hom, inv']
    · rw [← cancel_mono i]
      simp only [Category.assoc, hinv', hhom]
    · simp
  · refine Scheme.Hom.normalization.hom_ext _ _ _ g.fromNormalization ?_ ?_ ?_
    · simp [hom, inv']
    · rw [Category.assoc, hhom]
      exact hinv'
    · simp

end HodgeAtoms
