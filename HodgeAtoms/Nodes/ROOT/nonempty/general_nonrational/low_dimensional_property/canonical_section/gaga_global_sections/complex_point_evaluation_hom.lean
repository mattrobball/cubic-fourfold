module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.complex_point_locally_ringed_space
public import HodgeAtoms.Nodes.«def».holomorphic_structure_sheaf_hironaka_iso
public import Hironaka.Manifold.Sheaf.LocalRing
public import Mathlib.Geometry.RingedSpace.Stalks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.pointwise_evaluation_sheaf_morphism

public import Oka.Geometry.RingedSpace.LocallyRingedSpace.Modules
import Oka.AnalyticSpace.PullbackModulesStalk

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Regular evaluation as a morphism of locally ringed spaces from the complex points of a scheme
over `Spec ℂ`, smooth of relative dimension `d`, with holomorphic functions, to the scheme. This is
the class for which `exists_pointwiseEvaluationSheafMorphism` is proved. The specialisations
to `ℂ` and to the model `Fin d → ℂ` are intrinsic to holomorphic complex points modelled on
`ℂ^d`, whose structure sheaf is the sheaf of holomorphic functions. On sections it is the
pointwise evaluation morphism, carried to Hironaka's structure sheaf by the forward map of
`holomorphicStructureSheafHironakaIso`. -/
@[blueprint "complex_point_evaluation_hom"]
noncomputable def complexPointEvaluationHom
    (Y : Over (Spec (CommRingCat.of ℂ))) (d : ℕ) [SmoothOfRelativeDimension d Y.hom] :
    complexPointLocallyRingedSpace Y d ⟶ Y.left.toLocallyRingedSpace := by
  let φ := pointwiseEvaluationSheafMorphism Y d
  let hφ := pointwiseEvaluationSheafMorphism_apply Y d
  let a : TopCat.of (ComplexPoint Y) ⟶ Y.left.toTopCat :=
    TopCat.ofHom ⟨Point.underlying, ComplexPoint.continuous_underlying_to_zariski Y⟩
  let c : Y.left.presheaf ⟶
      (TopCat.Presheaf.pushforward CommRingCat a).obj
        (complexPointLocallyRingedSpace Y d).presheaf :=
    φ.hom ≫ (TopCat.Presheaf.pushforward CommRingCat a).map
      (holomorphicStructureSheafHironakaIso (E := Fin d → ℂ) (ComplexPoint Y)).hom.hom
  exact ⟨{ base := TopCat.ofHom ⟨Point.underlying, ComplexPoint.continuous_underlying_to_zariski Y⟩, c := c }, by
    intro z
    refine ⟨fun g hg => ?_⟩
    obtain ⟨U, hzU, s, rfl⟩ := Y.left.presheaf.exists_germ_eq g
    let α : (complexPointLocallyRingedSpace Y d).toPresheafedSpace ⟶ Y.left.toPresheafedSpace :=
      { base := TopCat.ofHom ⟨Point.underlying, ComplexPoint.continuous_underlying_to_zariski Y⟩, c := c }
    have hspec : ∀ (U : Y.left.Opens) (s : Γ(Y.left, U)) (z : ComplexPoint Y)
        (hz : Point.underlying z ∈ U),
        Manifold.contMDiffSheafCommRing.eval 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω (ComplexPoint Y) ℂ z
          ((Manifold.contMDiffSheafCommRing 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω (ComplexPoint Y) ℂ).presheaf.germ
            ((Opens.map α.base).obj U) z hz (α.c.app (op U) s)) = Point.evaluate U s z := by
      intro U s z hz
      apply Eq.trans (Manifold.contMDiffSheafCommRing.eval_germ _ _ _ _ _ _ _ _ _)
      exact hφ U s z hz
    have hgerm := PresheafedSpace.stalkMap_germ_apply α U z hzU s
    replace hg : IsUnit (α.stalkMap z (Y.left.presheaf.germ U (α z) hzU s)) := hg
    rw [hgerm] at hg
    let V : Opens (ComplexPoint Y) := (Opens.map α.base).obj U
    have hne : Manifold.contMDiffSheafCommRing.eval 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω
        (ComplexPoint Y) ℂ z
        ((Manifold.contMDiffSheafCommRing 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω (ComplexPoint Y) ℂ).presheaf.germ
          V z hzU (α.c.app (op U) s)) ≠ 0 :=
      (Manifold.contMDiffSheafCommRing.isUnit_stalk_iff 𝓘(ℂ, Fin d → ℂ) ω
        (ComplexPoint Y) _).mp hg
    have hunit : IsUnit (Point.evaluate U s z) :=
      isUnit_iff_ne_zero.mpr fun h0 => hne ((hspec U s z hzU).trans h0)
    exact (Y.left.mem_basicOpen s _ hzU).mp
      ((Point.mem_overOpen_basicOpen_iff_isUnit_evaluate s z hzU).mpr hunit)⟩

/-- The underlying continuous map of regular evaluation sends a point to its scheme point. -/
theorem complexPointEvaluationHom_base
    (Y : Over (Spec ↧ℂ)) (d : ℕ) [SmoothOfRelativeDimension d Y.hom] :
    (complexPointEvaluationHom Y d).base =
      TopCat.ofHom ⟨Point.underlying, ComplexPoint.continuous_underlying_to_zariski Y⟩ := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Regular evaluation on ring sheaves is pointwise evaluation followed by the forward
Hironaka structure-sheaf comparison. -/
theorem complexPointEvaluationHom_toRingSheafHom
    (Y : Over (Spec ↧ℂ)) (d : ℕ) [SmoothOfRelativeDimension d Y.hom] :
    let b := complexPointEvaluationHom Y d
    let K := Opens.grothendieckTopology ↑(complexPointLocallyRingedSpace Y d).toPresheafedSpace
    let P := (Opens.map b.base).sheafPushforwardContinuous RingCat
      (Opens.grothendieckTopology ↑Y.left.toLocallyRingedSpace.toPresheafedSpace) K
    let τ : _ ≅ (complexPointLocallyRingedSpace Y d).ringSheaf :=
      (sheafCompose K (forget₂ CommRingCat RingCat)).mapIso
        (holomorphicStructureSheafHironakaIso (E := Fin d → ℂ) (ComplexPoint Y))
    b.toRingSheafHom =
      pointwiseEvaluationRingSheafMorphism Y d b.base (complexPointEvaluationHom_base Y d).symm ≫
        P.map τ.hom := by
  dsimp only
  refine (LocallyRingedSpace.toRingSheafHom_eq_sheafRingHom _).trans ?_
  erw [pointwiseEvaluationRingSheafMorphism_eq_map]
  apply Sheaf.hom_ext
  exact Functor.whiskerRight_comp _ _ (forget₂ CommRingCat RingCat)

/-- On germs, regular evaluation is pointwise evaluation: the stalk map of regular
evaluation sends the germ of a regular section to the germ of its pointwise evaluation. -/
theorem complexPointEvaluationHom_stalkMap_germ
    (Y : Over (Spec (CommRingCat.of ℂ))) (d : ℕ) [SmoothOfRelativeDimension d Y.hom]
    (U : Y.left.Opens) (s : Γ(Y.left, U)) (z : ComplexPoint Y)
    (hz : Point.underlying z ∈ U) :
    (complexPointEvaluationHom Y d).stalkMap z
        (Y.left.presheaf.germ U ((complexPointEvaluationHom Y d).base z)
          (by rw [complexPointEvaluationHom_base]; exact hz) s) =
      (Manifold.structureSheaf ℂ (Fin d → ℂ) (ComplexPoint Y)).presheaf.germ
        ((Opens.map (TopCat.ofHom ⟨Point.underlying,
          ComplexPoint.continuous_underlying_to_zariski Y⟩)).obj U) z hz
        (((pointwiseEvaluationSheafMorphism Y d ≫
          (TopCat.Sheaf.pushforward CommRingCat
            (TopCat.ofHom ⟨Point.underlying,
              ComplexPoint.continuous_underlying_to_zariski Y⟩)).map
            (holomorphicStructureSheafHironakaIso (ComplexPoint Y)).hom).hom.app (op U) s)) := by
  erw [LocallyRingedSpace.stalkMap_germ_apply]
  rfl

end HodgeAtoms
