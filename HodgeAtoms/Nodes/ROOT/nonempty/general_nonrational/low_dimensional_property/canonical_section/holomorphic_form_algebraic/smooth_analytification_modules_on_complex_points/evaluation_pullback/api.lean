module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.carrier
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.complex_point_evaluation_hom
public import Oka.Geometry.RingedSpace.LocallyRingedSpace.Modules
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.carrier_public.analytificationOfModule

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Manifold

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- Tau Ceti's evaluation ring map is the Hironaka evaluation ring map followed by the inverse
structure-sheaf comparison, and the two maps induce the same module pullback. -/
theorem analytificationOfModule_eq_pullback_evaluation_inv
    (Y : Over (Spec (CommRingCat.of ℂ))) (m : ℕ) [SmoothOfRelativeDimension m Y.hom]
    (F : Y.left.Modules) :
    let b := complexPointEvaluationHom Y m
    let P := (Opens.map b.base).sheafPushforwardContinuous RingCat
      (Opens.grothendieckTopology ↑Y.left.toLocallyRingedSpace.toPresheafedSpace)
      (Opens.grothendieckTopology ↑(complexPointLocallyRingedSpace Y m).toPresheafedSpace)
    let τ : _ ≅ (complexPointLocallyRingedSpace Y m).ringSheaf := (sheafCompose (Opens.grothendieckTopology (ComplexPoint Y))
      (forget₂ CommRingCat RingCat)).mapIso
        (holomorphicStructureSheafHironakaIso (E := Fin m → ℂ) (ComplexPoint Y))
    let φ := pointwiseEvaluationRingSheafMorphism Y m b.base
      (complexPointEvaluationHom_base Y m).symm
    (φ = b.toRingSheafHom ≫ P.map τ.inv) ∧
      (analytificationOfModule Y m F =
        (SheafOfModules.pullback.{0} (F := Opens.map b.base)
          (b.toRingSheafHom ≫ P.map τ.inv)).obj F) := by
  let b := complexPointEvaluationHom Y m
  let J := Opens.grothendieckTopology ↑Y.left.toLocallyRingedSpace.toPresheafedSpace
  let K := Opens.grothendieckTopology ↑(complexPointLocallyRingedSpace Y m).toPresheafedSpace
  let : (Opens.map b.base).IsContinuous J K :=
    inferInstanceAs ((Opens.map b.base).IsContinuous
      (Opens.grothendieckTopology ↑Y.left.toLocallyRingedSpace.toPresheafedSpace)
      (Opens.grothendieckTopology ↑(complexPointLocallyRingedSpace Y m).toPresheafedSpace))
  let P := (Opens.map b.base).sheafPushforwardContinuous RingCat J K
  let R : Sheaf K RingCat :=
    (sheafCompose K (forget₂ CommRingCat RingCat)).obj
      (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin m → ℂ) (ComplexPoint Y))
  let τ : R ≅ (complexPointLocallyRingedSpace Y m).ringSheaf :=
    (sheafCompose K (forget₂ CommRingCat RingCat)).mapIso
      (holomorphicStructureSheafHironakaIso (E := Fin m → ℂ) (ComplexPoint Y))
  let pull (φ : Y.left.ringCatSheaf ⟶ P.obj R) : SheafOfModules.{0} R :=
    letI := PresheafOfModules.instIsRightAdjointPushforward φ.hom
    letI := SheafOfModules.instIsRightAdjointPushforward φ
    (SheafOfModules.pullback (F := Opens.map b.base) φ).obj F
  let φ : Y.left.ringCatSheaf ⟶ P.obj R :=
    pointwiseEvaluationRingSheafMorphism Y m b.base (complexPointEvaluationHom_base Y m).symm
  have hcomp : b.toRingSheafHom = φ ≫ P.map τ.hom :=
    complexPointEvaluationHom_toRingSheafHom Y m
  have hφ : φ = b.toRingSheafHom ≫ P.map τ.inv := by
    rw [hcomp, Category.assoc, ← P.map_comp, τ.hom_inv_id, P.map_id, Category.comp_id]
  change (φ = b.toRingSheafHom ≫ P.map τ.inv) ∧
    (analytificationOfModule Y m F = pull (b.toRingSheafHom ≫ P.map τ.inv))
  refine ⟨hφ, ?_⟩
  exact (analytificationOfModule_eq_pullback_pointwiseEvaluation Y m F b.base
    (complexPointEvaluationHom_base Y m).symm).trans (congrArg pull hφ)

end HodgeAtoms
