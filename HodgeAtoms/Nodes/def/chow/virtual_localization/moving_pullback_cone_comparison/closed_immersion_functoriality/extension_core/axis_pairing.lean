module
public import HodgeAtoms.Nodes.def.chow.virtual_localization.descended_moving_bundle.vertical_conormal
public import HodgeAtoms.Nodes.def.chow.refined_gysin_geometry_public.bundleChartSection
public import HodgeAtoms.Nodes.def.chow.virtual_localization.induced_normal_cone_embedding.api
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.normal_cone_section_value.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.section_value_at_cone_point.api
import TauCeti.CategoryTheory.Monoidal.Closed.Unit
public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped MonoidalCategory Classical
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

open Scheme.Modules MonoidalCategory MonoidalClosed

theorem coneSpecialization_axisPairing {U T : Scheme.{0}} (E : FiniteLocallyFreeSheaf U)
    (j : U ⟶ T) [AlgebraicGeometry.IsClosedImmersion j]
    (q : E.dual.obj ⟶ j.conormal.obj)
    (S : Over U) (p : S ⟶ Over.mk j.normalConeToBase) (θ : Γ(E.dual.obj, ⊤)) :
    ∃ l : (pullback S.hom).obj E.obj ⟶ 𝟙_ S.left.Modules,
      l.app ⊤ (unitHomEquivTop _ (totalSpaceHomEquiv E S (p ≫ normalConeToTotalSpace j E q))) =
        normalConeSectionValue j S p (q.app ⊤ θ) ∧
      ∀ s : Γ(E.obj, ⊤), l.app ⊤ (S.hom.pullbackSections E.obj ⊤ s) =
        S.hom.appTop ((verticalEvaluation E s).app ⊤ θ) := by
  let F := pullback S.hom
  let M := F.obj E.obj
  let d := (F.ihomComparison E.obj).app (𝟙_ U.Modules) ≫
    (ihom M).map (pullbackObjUnitIso S.hom).hom
  let w := S.hom.pullbackSections E.dual.obj ⊤ θ
  let t := (unitHomEquivTop (F.obj E.dual.obj)).symm w ≫ d
  let l : M ⟶ 𝟙_ S.left.Modules := uncurry' t
  have hl (s : 𝟙_ S.left.Modules ⟶ M) :
      l.app ⊤ (unitHomEquivTop M s) = (d ≫ (dualHomUnitEquiv M).symm s).app ⊤ w := by
    rw [← unitHomEquivTop_comp]
    unfold l
    rw [comp_uncurry'_eq_comp_dualHomUnitEquiv_symm]
    unfold t
    rw [Category.assoc, unitHomEquivTop_comp, Equiv.apply_symm_apply]
    rfl
  refine ⟨l, ?_, ?_⟩
  · have hd : IsIso d := by unfold d M F; infer_instance
    let Y := (FiniteLocallyFreeSheaf.toQuasicoherent U).obj E.dual
    let φ := p ≫ normalConeToTotalSpace j E q
    have he : totalSpaceHomEquiv E S φ =
        dualHomUnitEquiv M (inv d ≫ relativeSpecSymmetricAlgebraPullbackHomEquiv Y S φ) :=
      totalSpaceHomEquiv_apply E S φ
    rw [hl, he, Equiv.symm_apply_apply, IsIso.hom_inv_id_assoc]
    unfold Y φ
    rw [normalConeToTotalSpace_linearForm, normalConeSectionValue_def, conePointSectionValue_eq]
    exact congrArg (fun a => (relativeSpecSymmetricAlgebraPullbackHomEquiv j.conormal S
      (p ≫ (MorphismProperty.Over.forget _ _ U).map j.normalConeToNormalSheafOver)).app ⊤ a)
      (Scheme.Hom.pullbackSections_naturality S.hom _ ⊤ q θ)
  · intro s
    let v := S.hom.pullbackSections E.obj ⊤ s
    have hv := hl ((unitHomEquivTop M).symm v)
    rw [Equiv.apply_symm_apply] at hv
    refine hv.trans ?_
    have eq : F.map (verticalEvaluation E s) ≫ (pullbackObjUnitIso S.hom).hom =
        d ≫ (dualHomUnitEquiv M).symm ((unitHomEquivTop M).symm v) := by
      have h := verticalPullEvaluation F ((unitHomEquivTop E.obj).symm s)
      rw [show Functor.OplaxMonoidal.η F = _ from pullback_η S.hom] at h
      refine h.trans ?_
      rw [dualHomUnitEquiv_symm_apply]
      unfold M v F
      rw [unitHomEquivTop_symm_pullbackSections, pullback_ε]
      unfold d M F
      rw [MonoidalClosed.unitIsoSelf_hom, ← Category.assoc ((pre _).app _),
        leftUnitor_inv_naturality]
      simp only [Category.assoc]
      rw [← uncurry_eq, uncurry_pre]
    rw [← eq]
    refine Eq.trans (congrArg (fun a => (pullbackObjUnitIso S.hom).hom.app ⊤ a)
      (Scheme.Hom.pullbackSections_naturality S.hom _ ⊤ (verticalEvaluation E s) θ)) ?_
    have hw := Scheme.Hom.pullbackObjUnitIso_hom_app_pullbackSections_ε S.hom ⊤
      ((verticalEvaluation E s).app ⊤ θ)
    simp only [Scheme.Modules.sectionsFunctor_ε] at hw
    exact hw
end HodgeAtoms.Stack
