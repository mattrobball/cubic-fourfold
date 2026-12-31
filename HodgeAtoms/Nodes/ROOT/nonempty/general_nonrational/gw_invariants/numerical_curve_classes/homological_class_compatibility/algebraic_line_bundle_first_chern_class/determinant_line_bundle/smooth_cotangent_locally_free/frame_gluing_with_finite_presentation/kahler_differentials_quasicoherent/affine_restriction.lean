module

public meta import HodgeAtoms.Blueprint.Attr
import all TauCeti.AlgebraicGeometry.Modules.Differentials.Quasicoherent
import all TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
import all TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
public import Mathlib.Analysis.Complex.Basic

public section

open CategoryTheory Opposite AlgebraicGeometry

/-- On every affine chart, the restriction of the actual sheafification-based
relative differential sheaf is the tilde of the Kähler module for the scalar map
induced by `f`. The comparison is obtained from the native restriction and Spec
isomorphisms, after identifying the two scalar-presheaf constructions. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.smooth_cotangent_locally_free.frame_gluing_with_finite_presentation.kahler_differentials_quasicoherent.affine_restriction.affine_presentation.affine_kahler_sheafification_tilde_comparison"]
theorem affine_kahler_sheafification_tilde_comparison
    (Y : Scheme) (f : Y ⟶ Spec (CommRingCat.of ℂ)) (U : Y.affineOpens) :
    letI : IsOpenImmersion U.property.fromSpec :=
      IsAffineOpen.isOpenImmersion_fromSpec U.property
    Nonempty ((letI : (Y).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (Y).relativeDifferentials ℂ).restrict U.property.fromSpec ≅
      tilde (CommRingCat.KaehlerDifferential
        ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫
          f.appLE ⊤ (U : Y.Opens) (by simp)))) := by
  let : IsOpenImmersion U.property.fromSpec :=
    IsAffineOpen.isOpenImmersion_fromSpec U.property
  let : Y.Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩
  have hΩ : (letI : (Y).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (Y).relativeDifferentials ℂ) = Y.relativeDifferentials ℂ := by
    rfl
  let : Algebra ℂ Γ(Y, (U : Y.Opens)) :=
    ((Y.baseRingToStructurePresheaf ℂ).app (op (U : Y.Opens))).hom.toAlgebra
  let : U.property.fromSpec.IsOver (Spec (CommRingCat.of ℂ)) :=
    TauCeti.AlgebraicGeometry.isOver_fromSpec ℂ Y U
  rw [hΩ]
  exact ⟨TauCeti.AlgebraicGeometry.relativeDifferentialsRestrictIso ℂ U.property.fromSpec ≪≫
    TauCeti.AlgebraicGeometry.relativeDifferentialsSpecIso ℂ (CommRingCat.of Γ(Y, (U : Y.Opens)))⟩

/-- For every scheme over Spec ℂ and every affine open, the restriction of the
sheafification-based relative Kähler differential module sheaf admits a local
presentation as a cokernel of a map between free sheaves of modules. --/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.smooth_cotangent_locally_free.frame_gluing_with_finite_presentation.kahler_differentials_quasicoherent.affine_restriction.affine_presentation"]
theorem kahler_differentials_affine_presentation
    (Y : Scheme) (f : Y ⟶ Spec (CommRingCat.of ℂ)) (U : Y.affineOpens) :
    Nonempty ((letI : (Y).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (Y).relativeDifferentials ℂ).over (U : Y.Opens)).Presentation := by
  let : Y.Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩
  let : Algebra ℂ Γ(Y, (U : Y.Opens)) :=
    ((Y.baseRingToStructurePresheaf ℂ).app (op (U : Y.Opens))).hom.toAlgebra
  exact ⟨TauCeti.AlgebraicGeometry.affinePresentation ℂ Y U
    (presentationTilde (ModuleCat.of Γ(Y, (U : Y.Opens)) Ω[Γ(Y, (U : Y.Opens))⁄ℂ])
      .univ (by simp) _ (Submodule.span_eq _))⟩

/-- The actual sheafification-based Kähler differential module sheaf is quasi-coherent. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.smooth_cotangent_locally_free.frame_gluing_with_finite_presentation.kahler_differentials_quasicoherent.affine_restriction"]
theorem kahler_differentials_quasicoherent_affine_restriction
    (Y : Scheme) (f : Y ⟶ Spec (CommRingCat.of ℂ)) (U : Y.affineOpens) :
    ((letI : (Y).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (Y).relativeDifferentials ℂ).over (U : Y.Opens)).IsQuasicoherent := by
  exact SheafOfModules.Presentation.isQuasicoherent
    (kahler_differentials_affine_presentation Y f U).some
