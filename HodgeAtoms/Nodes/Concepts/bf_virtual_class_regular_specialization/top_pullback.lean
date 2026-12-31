module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.top_sections
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.conormal_frame
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.section_models.chart_transport.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.ordinary_scheme_base.section_pullback_bijective
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api.representedGlobalSectionsEvaluation_transport

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans

set_option quotPrecheck false in
local notation "TopChart" S =>
  (zariskiRestrictionSiteFunctor (schemeStack S).toSchPseudofunctor S
    ((schemeEtaleComparisonFunctor S).obj (Scheme.Etale.mk (𝟙 S))).object.v
    ((schemeEtaleComparisonFunctor S).obj (Scheme.Etale.mk (𝟙 S))).object.isEtale).obj ⊤

variable {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}

set_option backward.isDefEq.respectTransparency false in
/-- Pullback at the marked pair gives all sections on the full open,
with scalars given by the represented functions of the source. -/
theorem regularSpecialization_topPullback (hX : IsDeligneMumford X)
    (c : RelativeConeEmbeddingChart p) (Y : DifferentialStackModules X) :
    let Z := (normalSheafChartEtaleObject c).object
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj c.U)
    let η := inducedEtaleRingedToposMorphism c.toSource hX hU
    let M := (Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing (schemeStack c.U).toSchPseudofunctor) η).obj Y
    ∀ pt : (sectionPairPresheaf c.toSource Z hX hU).obj (op (TopChart c.U)),
      pt.1 = EtaleSiteHom.φ ((sliceChartFunctor hX Z).obj (TopChart c.U)).hom →
      ∃ e : Y.val.obj (op Z) ≃+ (schemeEtaleZariskiModulePresheaf c.U M).obj (op ⊤),
        (∀ y, cast (etaleZariskiDirectImage_obj_eq_top c.U M ⊤) (e y) =
          etaleSectionPullbackPub c.toSource hX hU Y Z (TopChart c.U) pt y) ∧
        ∀ (r : Γ(c.U, ⊤)) y,
          e (chartRingSection X Z ((representedGlobalSectionsEvaluation c.U).symm r) • y) =
            (r : c.U.ringCatSheaf.obj.obj (op ⊤)) • e y := by
  intro Z hU η M pt hpt
  have hf : pt.1 = AlgSpace.ofScheme.map (⊤ : c.U.Opens).ι := by
    rw [hpt]
    ext T x
    change (x ≫ (⊤ : c.U.Opens).ι) ≫ 𝟙 c.U = x ≫ (⊤ : c.U.Opens).ι
    rw [Category.comp_id]
  have hi : IsIso pt.1 := by
    rw [hf, ← Scheme.topIso_hom]
    infer_instance
  let f : Y.val.obj (op Z) ≃+ M.val.obj (op (TopChart c.U)) :=
    AddEquiv.ofBijective (AddMonoidHom.mk' (etaleSectionPullbackPub c.toSource hX hU Y Z
      (TopChart c.U) pt) (by intros; apply etaleSectionPullbackPub_add))
      (etaleSectionPullbackPub_bijective_of_isIso hX hU c.toSource c.etale Y Z _ pt)
  let a : M.val.obj (op (TopChart c.U)) ≃+ (schemeEtaleZariskiModulePresheaf c.U M).obj (op ⊤) :=
    { toEquiv := (Equiv.cast (etaleZariskiDirectImage_obj_eq_top c.U M ⊤)).symm
      map_add' := etaleZariskiDirectImage_add_top c.U M }
  refine ⟨f.trans a, fun y => a.symm_apply_apply (f y), fun r y => ?_⟩
  apply a.symm.injective
  rw [AddEquiv.trans_apply, a.symm_apply_apply]
  refine (etaleSectionPullbackPub_smul _ _ _ _ _ _ _ _ _).trans ?_
  refine Eq.trans ?_ (etaleZariskiDirectImage_smul_top c.U M r (f y)).symm
  have htop : (c.U.restrictFunctorΓ.inv.app (op ⊤)) r = ((⊤ : c.U.Opens).ι).appTop r := by
    rw [Scheme.restrictFunctorΓ_inv_app]
    simp only [Scheme.Hom.appTop]
    exact congrArg (fun g => c.U.presheaf.map g r) (Subsingleton.elim _ _)
  rw [htop, hf, chartRingSection_eq]
  exact congrArg (fun z => (toSheafify (etaleTopology (schemeStack c.U).toSchPseudofunctor)
    (structurePresheaf (schemeStack c.U).toSchPseudofunctor)).app (op (TopChart c.U)) z • f y)
    (representedGlobalSectionsEvaluation_transport c.U _ (⊤ : c.U.Opens).ι r)

end HodgeAtoms.Stack
