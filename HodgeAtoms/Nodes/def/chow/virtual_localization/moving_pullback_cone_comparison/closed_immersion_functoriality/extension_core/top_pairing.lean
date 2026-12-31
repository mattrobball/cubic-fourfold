module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.lift_representative
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.frame_differential_pull
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.common_embedding
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.overlap_data.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.comm_dual_section_pull
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.atlas_facts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.ordinary_scheme_base.section_pullback_bijective
import HodgeAtoms.Nodes.def.stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.common_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.modulePullback_preserves_finiteLocallyFree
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

private theorem linearEquiv_of_shared_source {A U V E L : Type*} [CommRing A]
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup E] [AddCommGroup L]
    [Module A E] [Module A L] (a : V ≃+ E) (l : U ≃+ L) (b : U ≃+ V)
    (s : A → U → U) (hl : ∀ r v, l (s r v) = r • l v)
    (ha : ∀ r v, a (b (s r v)) = r • a (b v)) :
    ∃ c : L ≃ₗ[A] E, ∀ f : V → L, (∀ v, l v = f (b v)) → ∀ z, c (f z) = a z := by
  let c := (l.symm.trans b).trans a
  have cl (v : U) : c (l v) = a (b v) := congrArg (fun z => a (b z)) (l.symm_apply_apply v)
  have hc : ∀ (r : A) (x : L), c (r • x) = r • c x := by
    intro r x
    obtain ⟨v, rfl⟩ := l.surjective x
    rw [← hl, cl, cl, ha]
  refine ⟨{ c with map_smul' := hc }, ?_⟩
  intro f hf z
  obtain ⟨v, rfl⟩ := b.surjective z
  exact (congrArg c (hf v).symm).trans (cl v)

open scoped Classical
set_option backward.isDefEq.respectTransparency false in
seal Sheaf.modulePullback inducedEtaleRingedToposMorphism in
theorem coneSpecialization_topPairing {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (hX : IsDeligneMumford X)
    {K : DerivedCategory Mod(X.toSchPseudofunctor)} (P : GlobalTwoTermPresentation X hX K)
    (W' : RelativeConeEmbeddingChart p)
    (E : Type*) [AddCommGroup E] [Module Γ(W'.U, ⊤) E] :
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
  ∀ (a : Y₂.val.obj (op Z) ≃+ E),
    (∀ (r : Γ(W'.U, ⊤)) v, a (chartRingSection X Z
      ((representedGlobalSectionsEvaluation W'.U).symm r) • v) = r • a v) →
  ∃ c : L ≃ₗ[Γ(W'.U, ⊤)] E,
  ∀ (pt : (sectionPairPresheaf W'.toSource Z hX hU).obj (op T)),
    (∃ f : ((sliceChartFunctor hX Z).obj T).left ⟶ Z,
      f = ((sliceChartFunctor hX Z).obj T).hom ∧ pt.1 = EtaleSiteHom.φ f ∧
      ∀ (Q : Scheme.{0}ᵒᵖ) (z : T.V.obj.obj Q),
        HEq (((Pseudofunctor.StrongTrans.isoApp pt.2.symm ⟨Q⟩).hom.toNatTrans).app
          (ULift.up (Discrete.mk z))) ((EtaleSiteHom.α f Q z).hom)) →
    ∀ v, c (etaleSectionPullbackPub W'.toSource hX hU Y₂ Z T pt v) = a v := by
  intro g Y₂ R Z hU RU η pull trivialChart opensSite T ρ τ L
  let : Module Γ(W'.U, ⊤) L := Module.compHom L τ
  intro a ha
  obtain ⟨q, hq, -, l, hl, ht⟩ := coneSpecialization_commonTransport hX P W'
  have hi : IsIso q.1 := by rw [hq]; infer_instance
  have hg : IsRepresentableWith (HoldsViaSome @Etale) g :=
    isRepresentableWith_of_fiberwiseEquiv_holdsViaSome (fun _ => by infer_instance) g
      (StackInGroupoids.Hom.isFiberwiseEquiv_id X)
  let b : P.neg.val.obj (op Z) ≃+ Y₂.val.obj (op Z) :=
    AddEquiv.ofBijective (AddMonoidHom.mk' (etaleSectionPullbackPub g hX hX P.neg Z Z q)
      (by intros; apply etaleSectionPullbackPub_add))
      (etaleSectionPullbackPub_bijective_of_isIso hX hX g hg P.neg Z Z q)
  let s := fun (r : Γ(W'.U, ⊤)) (v : P.neg.val.obj (op Z)) =>
    chartRingSection X Z ((representedGlobalSectionsEvaluation W'.U).symm r) • v
  have hab : ∀ r v, a (b (s r v)) = r • a (b v) := by
    intro r v
    refine Eq.trans (congrArg a ?_) (ha r (b v))
    have hs := etaleSectionPullbackPub_smul g hX hX P.neg Z Z q
      ((representedGlobalSectionsEvaluation W'.U).symm r) v
    have h : q.1.hom = 𝟙 Z.V.obj := by rw [hq]; rfl
    rw [h, globalFunctionsMap_id_apply] at hs
    exact hs
  obtain ⟨c, hc⟩ := linearEquiv_of_shared_source (A := Γ(W'.U, ⊤)) (L := L) a l b s hl hab
  refine ⟨c, ?_⟩
  intro pt hp
  exact hc (etaleSectionPullbackPub W'.toSource hX hU Y₂ Z T pt) (ht pt hp)
end HodgeAtoms.Stack
