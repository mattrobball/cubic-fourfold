module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.lift_representative
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.frame_differential_pull
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.common_embedding
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.overlap_data.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.atlas_facts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.ordinary_scheme_base.section_pullback_bijective
import HodgeAtoms.Nodes.def.stack_layer.represented_global_sections_evaluation.api.representedGlobalSectionsEvaluation_transport
import HodgeAtoms.Nodes.def.stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api.alpha_components
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.smoothRestrictionAutomorphismAux
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HomologicalComplex

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "Mod(" X ")" => SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X))

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks

open scoped Classical
set_option backward.isDefEq.respectTransparency false in
theorem coneSpecialization_commonTransport {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (hX : IsDeligneMumford X)
    {K : DerivedCategory Mod(X.toSchPseudofunctor)} (P : GlobalTwoTermPresentation X hX K)
    (W' : RelativeConeEmbeddingChart p) :
  let g := 𝟙 X.toSchPseudofunctor
  let Y₂ := (Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism g hX hX)).obj P.neg
  let R := structureSheafCommRing X.toSchPseudofunctor
  let Z := (normalSheafChartEtaleObject W').object
  let hU : IsDeligneMumford (schemeStack W'.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W'.U)
  let RU := structureSheafCommRing (schemeStack W'.U).toSchPseudofunctor
  let η : Sheaf.RingedToposMorphism R RU := inducedEtaleRingedToposMorphism W'.toSource hX hU
  let pull : Mod(X.toSchPseudofunctor) ⥤ Mod((schemeStack W'.U).toSchPseudofunctor) := Sheaf.modulePullback R RU η
  let trivialChart := ((schemeEtaleComparisonFunctor W'.U).obj (Scheme.Etale.mk (𝟙 W'.U))).object
  let opensSite := zariskiRestrictionSiteFunctor (schemeStack W'.U).toSchPseudofunctor W'.U trivialChart.v trivialChart.isEtale
  let T := opensSite.obj ⊤
  let ρ := RingHom.id Γ(W'.U, ⊤)
  let τ : Γ(W'.U, ⊤) →+* (ringCatSheaf (structureSheafCommRing (schemeStack W'.U).toSchPseudofunctor)).obj.obj (op T) :=
      ((toSheafify (etaleTopology (schemeStack W'.U).toSchPseudofunctor)
        (structurePresheaf (schemeStack W'.U).toSchPseudofunctor)).app (op T)).hom.comp
          ((representedGlobalSectionsEvaluation (⊤ : W'.U.Opens).toScheme).symm.toRingHom.comp
            ((⊤ : W'.U.Opens).ι.appTop.hom.comp ρ))
  let L := (pull.obj Y₂).val.obj (op T)
  letI : Module Γ(W'.U, ⊤) L := Module.compHom L τ
  ∃ (q : (sectionPairPresheaf g Z hX hX).obj (op Z))
    (_ : q.1 = 𝟙 Z.V)
    (_ : ∀ (Q : Scheme.{0}ᵒᵖ) (z : Z.V.obj.obj Q),
       HEq ((q.2.hom.as.app ⟨Q⟩).toNatTrans.app (ULift.up (Discrete.mk z)))
         (𝟙 ((Z.v.app ⟨Q⟩).toFunctor.obj (ULift.up (Discrete.mk z)))))
    (l : P.neg.val.obj (op Z) ≃+ L),
    (∀ (r : Γ(W'.U, ⊤)) v, l (chartRingSection X Z
      ((representedGlobalSectionsEvaluation W'.U).symm r) • v) = r • l v) ∧
  ∀ (pt : (sectionPairPresheaf W'.toSource Z hX hU).obj (op T)),
    (∃ f : ((sliceChartFunctor hX Z).obj T).left ⟶ Z,
      f = ((sliceChartFunctor hX Z).obj T).hom ∧ pt.1 = EtaleSiteHom.φ f ∧
      ∀ (Q : Scheme.{0}ᵒᵖ) (z : T.V.obj.obj Q),
        HEq (((Pseudofunctor.StrongTrans.isoApp pt.2.symm ⟨Q⟩).hom.toNatTrans).app
          (ULift.up (Discrete.mk z))) ((EtaleSiteHom.α f Q z).hom)) →
    ∀ v, l v = etaleSectionPullbackPub W'.toSource hX hU Y₂ Z T pt
      (etaleSectionPullbackPub g hX hX P.neg Z Z q v) := by
  intro g Y₂ R Z hU RU η pull trivialChart opensSite T ρ τ L
  let q : (sectionPairPresheaf g Z hX hX).obj (op Z) :=
    ⟨𝟙 Z.V, (EtaleSiteHom.iso (𝟙 Z)).symm ≪≫ (Pseudofunctor.StrongTrans.rightUnitor Z.v).symm⟩
  let a := ((sliceChartFunctor hX Z).obj T).hom
  let t : (sectionPairPresheaf W'.toSource Z hX hU).obj (op T) :=
    ⟨a.φ, a.iso.symm⟩
  have ht : t.1 = AlgSpace.ofScheme.map (⊤ : W'.U.Opens).ι := by
    ext V x
    change (x ≫ (⊤ : W'.U.Opens).ι) ≫ 𝟙 W'.U = x ≫ (⊤ : W'.U.Opens).ι
    rw [Category.comp_id]
  have hi : IsIso t.1 := by
    rw [ht, ← Scheme.topIso_hom]
    infer_instance
  have hq : IsIso q.1 := by change IsIso (𝟙 Z.V); infer_instance
  have hg : IsRepresentableWith (HoldsViaSome @Etale) g :=
    isRepresentableWith_of_fiberwiseEquiv_holdsViaSome (fun _ => by infer_instance) g
      (StackInGroupoids.Hom.isFiberwiseEquiv_id X)
  let l : P.neg.val.obj (op Z) ≃+ L :=
    AddEquiv.ofBijective (AddMonoidHom.mk'
      (fun v => etaleSectionPullbackPub W'.toSource hX hU Y₂ Z T t
        (etaleSectionPullbackPub g hX hX P.neg Z Z q v))
      (by intros; simp only [etaleSectionPullbackPub_add]))
      ((etaleSectionPullbackPub_bijective_of_isIso hX hU W'.toSource W'.etale Y₂ Z T t).comp
        (etaleSectionPullbackPub_bijective_of_isIso hX hX g hg P.neg Z Z q))
  refine ⟨q, rfl, ?_, l, ?_, ?_⟩
  · intro Q z
    dsimp [q]
    simp
    rw [← EtaleSiteHom.alpha_inv_app]
    apply (cancel_epi (EtaleSiteHom.α (𝟙 Z) Q z).hom).mp
    rw [Iso.hom_inv_id, etaleSiteHom_id_α_gen]
    exact (Category.id_comp _).symm
  · intro r v
    change etaleSectionPullbackPub W'.toSource hX hU Y₂ Z T t
      (etaleSectionPullbackPub g hX hX P.neg Z Z q _) = τ r • l v
    rw [etaleSectionPullbackPub_smul, etaleSectionPullbackPub_smul, ht, chartRingSection_eq]
    have hqf : q.1.hom = 𝟙 Z.V.obj := rfl
    rw [hqf, globalFunctionsMap_id_apply]
    have h₂ := representedGlobalSectionsEvaluation_transport W'.U _ (⊤ : W'.U.Opens).ι r
    exact congrArg (fun z => (toSheafify (etaleTopology (schemeStack W'.U).toSchPseudofunctor)
      (structurePresheaf (schemeStack W'.U).toSchPseudofunctor)).app (op T) z • l v) h₂
  · rintro pt ⟨f, rfl, hp, he⟩ v
    have eq : pt = t := by
      obtain ⟨φ, α⟩ := pt
      change φ = a.φ at hp
      subst φ
      have hα : α.symm = a.iso := by
        ext Q z
        have hv := he Q.as z.down.as
        rw [Pseudofunctor.StrongTrans.isoApp_hom, EtaleSiteHom.alpha_hom_app] at hv
        exact eq_of_heq hv
      exact congrArg (fun i => Sigma.mk a.φ i) (Iso.symm_eq_iff.mp hα)
    rw [eq]
    rfl
end HodgeAtoms.Stack
