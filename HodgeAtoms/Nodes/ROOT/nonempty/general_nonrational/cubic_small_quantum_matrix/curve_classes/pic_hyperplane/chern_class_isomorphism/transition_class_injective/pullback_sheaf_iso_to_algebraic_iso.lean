module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.pointwise_evaluation_sheaf_morphism
public import Mathlib.AlgebraicGeometry.Modules.Presheaf
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pic_hyperplane.chern_class_isomorphism.transition_class_injective.analytification_modules_reflects_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pic_hyperplane.chern_class_isomorphism.transition_class_injective.invertible_oka_coherent
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.scheme_lft_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.holomorphic_form_algebraic.smooth_analytification_modules_on_complex_points.comparison_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.holomorphic_form_algebraic.smooth_analytification_modules_on_complex_points.stalk_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.holomorphic_form_algebraic.smooth_analytification_modules_on_complex_points.stalk_surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.holomorphic_form_algebraic.projective_analytification_complex_points_homeomorph
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.holomorphic_form_algebraic.smooth_analytification_modules_on_complex_points.evaluation_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.carrier
import Mathlib.Geometry.RingedSpace.OpenImmersion
import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
import Hironaka.Scheme.IdealSheaf.Order.Semicontinuity
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RingedPoint
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposModuleAdjunction
import Oka.Analytification.GAGA.SheafAnalytification
import Oka.Geometry.RingedSpace.LocallyRingedSpace.ModulesComp

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open TopologicalSpace.Opens
open scoped Manifold ContDiff

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- GAGA reflects an isomorphism between the pullbacks of algebraic invertible sheaves along the
pointwise evaluation map of a smooth projective complex scheme. -/
@[blueprint "pullback_sheaf_iso_to_algebraic_iso"]
theorem pullbackSheafIso_to_algebraicIso
    (Y : Over (Spec ↧ℂ)) (d : ℕ) [SmoothOfRelativeDimension d Y.hom]
    [IsProjective Y.hom]
    (L M : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left)
    (a : TopCat.of (ComplexPoint Y) ⟶ Y.left.toTopCat)
    (ha : ∀ z, a z = Point.underlying (Point.map (𝟙 Y) z))
    [hSite : (Opens.map a).IsContinuous
      (Opens.grothendieckTopology Y.left)
      (Opens.grothendieckTopology (ComplexPoint Y))]
    (φ : Y.left.ringCatSheaf ⟶
      ((Opens.map a).sheafPushforwardContinuous RingCat
        (Opens.grothendieckTopology Y.left)
        (Opens.grothendieckTopology (ComplexPoint Y))).obj
          ((sheafCompose _ (forget₂ CommRingCat RingCat)).obj
            (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))))
    [hPresheafPushforward : (PresheafOfModules.pushforward φ.hom).IsRightAdjoint]
    [hSheafPushforward : (SheafOfModules.pushforward φ).IsRightAdjoint]
    (hφ : ∀ (U : Y.left.Opens) (s : Γ(Y.left, U))
      (z : ComplexPoint Y) (hz : a z ∈ U),
      TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) _ (op ((Opens.map a).obj U))
        (φ.hom.app (op U) s) ⟨z, hz⟩ = Point.evaluate U s (Point.map (𝟙 Y) z)) :
    Nonempty ((SheafOfModules.pullback φ).obj L.obj ≅
      (SheafOfModules.pullback φ).obj M.obj) →
    Nonempty (L.obj ≅ M.obj) := by
  intro h
  classical
  have hLFT : LocallyOfFiniteType Y.hom := inferInstance
  have ha_eq : a = (complexPointEvaluationHom Y d).base := by
    ext z
    rw [ha z]
    simp only [complexPointEvaluationHom_base, Point.map_id]
    rfl
  cases ha_eq
  let φcan := pointwiseEvaluationRingSheafMorphism Y d
    (complexPointEvaluationHom Y d).base (complexPointEvaluationHom_base Y d).symm
  have hφeq : φ = φcan := by
    apply Sheaf.hom_ext
    ext U s
    apply TauCeti.holomorphicStructureSheaf.ext
    intro x
    obtain ⟨z, hz⟩ := x
    have hz' : Point.underlying z ∈ U.unop := by
      have hz2 := hz
      rw [complexPointEvaluationHom_base] at hz2
      exact hz2
    have hzφ : (ConcreteCategory.hom (complexPointEvaluationHom Y d).base) z ∈
        U.unop := hz
    calc TauCeti.holomorphicStructureSheaf.toFun _ _ _
          (φ.hom.app (op U.unop) s) ⟨z, hzφ⟩ = Point.evaluate U.unop s z := by
          have h1 := hφ U.unop s z hzφ
          rw [Point.map_id] at h1
          exact h1
      _ = TauCeti.holomorphicStructureSheaf.toFun _ _ _
          ((pointwiseEvaluationSheafMorphism Y d).hom.app (op U.unop) s) ⟨z, hz'⟩ :=
          (pointwiseEvaluationSheafMorphism_apply Y d U.unop s z hz').symm
      _ = TauCeti.holomorphicStructureSheaf.toFun _ _ _
          (φcan.hom.app (op U.unop) s) ⟨z, hzφ⟩ := by
          show TauCeti.holomorphicStructureSheaf.toFun _ _ _
              ((pointwiseEvaluationSheafMorphism Y d).hom.app (op U.unop) s) ⟨z, hz'⟩ =
            TauCeti.holomorphicStructureSheaf.toFun _ _ _
              ((pointwiseEvaluationRingSheafMorphism Y d
                (complexPointEvaluationHom Y d).base
                (complexPointEvaluationHom_base Y d).symm).hom.app (op U.unop) s) ⟨z, hzφ⟩
          generalize (complexPointEvaluationHom_base Y d).symm = pf
          revert hzφ pf
          rw [complexPointEvaluationHom_base]
          intro pf hzφ
          erw [pointwiseEvaluationRingSheafMorphism_eq_map]
          exact rfl
  subst hφeq
  let T := schemeLFTOfOverComplex Y hLFT
  let K := Opens.grothendieckTopology
    ↑(complexPointLocallyRingedSpace Y d).toPresheafedSpace
  let Rτ : Sheaf K RingCat :=
    (sheafCompose K (forget₂ CommRingCat RingCat)).obj
      (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))
  -- Sealed: equivalence Oka modules ≃ TauCeti holomorphic modules on complex points.
  have hE : ∃ E : SheafOfModules (ComplexAnalytic.analytification.obj T).toLocallyRingedSpace.ringSheaf ≌
      SheafOfModules Rτ, ∀ F : Y.left.Modules,
      Nonempty (E.functor.obj ((ComplexAnalytic.analytificationModules T).obj F) ≅
        (SheafOfModules.pullback φcan).obj F) := by
    let τ : Rτ ≅ (complexPointLocallyRingedSpace Y d).ringSheaf :=
      (sheafCompose K (forget₂ CommRingCat RingCat)).mapIso
        (holomorphicStructureSheafHironakaIso (E := Fin d → ℂ) (ComplexPoint Y))
    -- Generic identity-site change-of-rings (restrictScalars; ready-made unit/counit).
    let Eτ : SheafOfModules (complexPointLocallyRingedSpace Y d).ringSheaf ≌
        SheafOfModules Rτ :=
      CategoryTheory.Equivalence.mk
        (SheafOfModules.restrictScalars τ.hom)
        (SheafOfModules.restrictScalars τ.inv)
        (Stacks.Sheaves.RingedPoint.sheafRestrictScalarsCompIsoId
          τ.hom τ.inv τ.inv_hom_id).symm
        (Stacks.Sheaves.RingedPoint.sheafRestrictScalarsCompIsoId
          τ.inv τ.hom τ.hom_inv_id)
    obtain ⟨e, he⟩ := projectiveAnalytificationComplexPointsHomeomorph Y hLFT
    obtain ⟨q, hq, hqa⟩ := smoothComplexPointComparisonMorphism Y d hLFT e he
    have stalkIso (z : (complexPointLocallyRingedSpace Y d).toSheafedSpace) :
        IsIso (q.stalkMap z) :=
      (ConcreteCategory.isIso_iff_bijective _).2
        ⟨smoothComplexPointComparisonStalkInjective Y d hLFT e q hq hqa z,
          smoothComplexPointComparisonStalkSurjective Y d hLFT e q hq hqa z⟩
    have : LocallyRingedSpace.IsOpenImmersion q :=
      LocallyRingedSpace.IsOpenImmersion.of_stalk_iso q (hq.symm ▸ e.symm.isOpenEmbedding)
    have : Epi q.base := by
      rw [hq]
      infer_instance
    have : IsIso q := LocallyRingedSpace.IsOpenImmersion.to_iso q
    let i : (ComplexAnalytic.analytification.obj T).toLocallyRingedSpace ≅
        complexPointLocallyRingedSpace Y d := (asIso q).symm
    have hcomp : i.inv ≫ ComplexAnalytic.analytificationπLRS T =
        complexPointEvaluationHom Y d := by
      simpa [i] using hqa
    have idPull (X : LocallyRingedSpace.{0}) :
        (𝟙 X : X ⟶ X).pullbackModules ≅ 𝟭 _ :=
      SheafOfModules.pullbackId X.ringSheaf
    let Eqv : SheafOfModules (complexPointLocallyRingedSpace Y d).ringSheaf ≌
        SheafOfModules (ComplexAnalytic.analytification.obj T).toLocallyRingedSpace.ringSheaf :=
      CategoryTheory.Equivalence.mk i.hom.pullbackModules i.inv.pullbackModules
        (LocallyRingedSpace.Hom.pullbackModulesComp i.inv i.hom ≪≫
          LocallyRingedSpace.Hom.pullbackModulesCongr i.inv_hom_id ≪≫ idPull _).symm
        (LocallyRingedSpace.Hom.pullbackModulesComp i.hom i.inv ≪≫
          LocallyRingedSpace.Hom.pullbackModulesCongr i.hom_inv_id ≪≫ idPull _)
    let E : SheafOfModules (ComplexAnalytic.analytification.obj T).toLocallyRingedSpace.ringSheaf ≌
        SheafOfModules Rτ :=
      Eqv.symm.trans Eτ
    -- extendScalars τ.inv ⊣ restrictScalars τ.inv ≅ Eτ.functor = restrictScalars τ.hom.
    have extend_iso_restrict :
        Stacks.Sheaves.ModuleAdjunction.extendScalars τ.inv ≅
          SheafOfModules.restrictScalars τ.hom :=
      Adjunction.leftAdjointUniq
        (Stacks.Sheaves.ModuleAdjunction.extendRestrictScalarsAdjunction τ.inv)
        Eτ.toAdjunction
    let P := (Opens.map (complexPointEvaluationHom Y d).base).sheafPushforwardContinuous
      RingCat
      (Opens.grothendieckTopology ↑Y.left.toLocallyRingedSpace.toPresheafedSpace) K
    let : (Opens.map (complexPointEvaluationHom Y d).base).IsContinuous
        (Opens.grothendieckTopology ↑Y.left.toLocallyRingedSpace.toPresheafedSpace)
        (Opens.grothendieckTopology
          ↑(complexPointLocallyRingedSpace Y d).toPresheafedSpace) :=
      inferInstanceAs ((Opens.map (complexPointEvaluationHom Y d).base).IsContinuous
        (Opens.grothendieckTopology ↑Y.left.toLocallyRingedSpace.toPresheafedSpace)
        (Opens.grothendieckTopology
          ↑(complexPointLocallyRingedSpace Y d).toPresheafedSpace))
    refine ⟨E, fun F => ?_⟩
    have hobj_eq : (SheafOfModules.pullback
          ((complexPointEvaluationHom Y d).toRingSheafHom ≫ P.map τ.inv)).obj F =
        (SheafOfModules.pullback φcan).obj F :=
      congrArg (fun ψ => (SheafOfModules.pullback ψ).obj F)
        (analytificationOfModule_eq_pullback_evaluation_inv Y d F).1.symm
    have step1 : (SheafOfModules.restrictScalars τ.hom).obj
          ((LocallyRingedSpace.Hom.pullbackModules i.inv).obj
            ((ComplexAnalytic.analytificationπLRS T).pullbackModules.obj F)) ≅
        (SheafOfModules.restrictScalars τ.hom).obj
          ((complexPointEvaluationHom Y d).pullbackModules.obj F) :=
      (SheafOfModules.restrictScalars τ.hom).mapIso
        ((LocallyRingedSpace.Hom.pullbackModulesComp i.inv
            (ComplexAnalytic.analytificationπLRS T)).app F ≪≫
          (LocallyRingedSpace.Hom.pullbackModulesCongr hcomp).app F)
    exact ⟨step1 ≪≫
        (extend_iso_restrict.symm.app _) ≪≫
        (SheafOfModules.pullbackComp (G := 𝟭 _) (K' := K) (R' := Rτ)
          (complexPointEvaluationHom Y d).toRingSheafHom
          (Stacks.Sheaves.ModuleAdjunction.changeOfRingsStructureMap τ.inv)).app F ≪≫
        eqToIso hobj_eq⟩
  obtain ⟨E, hcomp_obj⟩ := hE
  obtain ⟨hiso⟩ := h
  obtain ⟨hcL⟩ := hcomp_obj L.obj
  obtain ⟨hcM⟩ := hcomp_obj M.obj
  have hEiso : E.functor.obj ((ComplexAnalytic.analytificationModules T).obj L.obj) ≅
      E.functor.obj ((ComplexAnalytic.analytificationModules T).obj M.obj) :=
    hcL ≪≫ hiso ≪≫ hcM.symm
  have hA : (ComplexAnalytic.analytificationModules T).obj L.obj ≅
      (ComplexAnalytic.analytificationModules T).obj M.obj :=
    E.unitIso.app _ ≪≫ E.inverse.mapIso hEiso ≪≫ (E.unitIso.app _).symm
  have : TauCeti.SheafOfModules.IsInvertible (R := Y.left.ringCatSheaf) L.obj := L.property
  have : TauCeti.SheafOfModules.IsInvertible (R := Y.left.ringCatSheaf) M.obj := M.property
  have : IsLocallyNoetherian Y.left := Y.hom.isLocallyNoetherian_of_field
  have : SheafOfModules.IsCoherent L.obj := invertibleOkaCoherent L.obj
  have : SheafOfModules.IsCoherent M.obj := invertibleOkaCoherent M.obj
  have hT : ComplexAnalytic.IsProjectiveℂ T := scheme_lft_projective Y hLFT
  exact analytificationModules_reflectsIso T hT L.obj M.obj ⟨hA⟩

end HodgeAtoms
