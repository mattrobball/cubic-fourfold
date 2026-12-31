module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.lift_representative
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.frame_differential_pull
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.common_embedding
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.overlap_data.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.comm_dual_section_pull
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.atlas_facts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.ordinary_scheme_base.section_pullback_bijective
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.chart_pairing
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.top_pairing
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

open scoped Classical
set_option backward.isDefEq.respectTransparency false in
seal Sheaf.modulePullback inducedEtaleRingedToposMorphism in
theorem coneSpecialization_commonPairing {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (hX : IsDeligneMumford X)
    {K : DerivedCategory Mod(X.toSchPseudofunctor)} (P : GlobalTwoTermPresentation X hX K)
    (B : StackFiniteLocallyFreeModule X)
    (dual : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
      (stackFiniteLocallyFree_toEtale B) ≅ P.neg.dual)
    (W' : RelativeConeEmbeddingChart p) [IsAffine W'.U] :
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
  ∃ l : L ≃ₗ[Γ(W'.U, ⊤)] Module.Dual Γ(W'.U, ⊤) (B.carrier.val.obj (op W'.point)),
    ∀ (W : RelativeConeEmbeddingChart p)
      (sq : EmbeddingChartMorphism (g := g) (i := 𝟙 S.toSchPseudofunctor) (λ_ p ≪≫ (ρ_ p).symm) W W')
      {n : ℕ} (b₀ : Module.Basis (Fin n) Γ(W.U, ⊤) (B.carrier.val.obj (op W.point))),
    let Z₁ := (normalSheafChartEtaleObject W).object
    ∀ (ub : Fin n → ModuleCat.sectionsSubmodule (etaleSectionsFunctor B.carrier Z₁))
      (y : Fin n → P.neg.val.obj (op Z₁))
      (_ : ∀ i, (ub i).1 (Functor.elementsMk Z₁.V.obj (op W.U) (𝟙 W.U)) = b₀ i)
      (_ : ∀ i h, evaluateSheafDualSection (structureSheafCommRing X.toSchPseudofunctor) P.neg Z₁
        (y h) (dual.hom.val.app (op Z₁) (stackFiniteLocallyFree_toEtaleSection B (op Z₁) (ub i))) =
          if i = h then 1 else 0),
  let u : (sectionPairPresheaf g Z₁ hX hX).obj (op Z) :=
    ⟨AlgSpace.ofScheme.map sq.h, Bicategory.whiskerRightIso (B := SchPseudofunctor.{0})
      (eqToIso (schemeStackMap_def sq.h).symm) W.toSource ≪≫ sq.c₁.symm⟩
  let y' := fun k => etaleSectionPullbackPub g hX hX P.neg Z₁ Z u (y k)
  ∀ (pt : (sectionPairPresheaf W'.toSource Z hX hU).obj (op T)),
    (∃ f : ((sliceChartFunctor hX Z).obj T).left ⟶ Z,
      f = ((sliceChartFunctor hX Z).obj T).hom ∧ pt.1 = EtaleSiteHom.φ f ∧
      ∀ (Q : Scheme.{0}ᵒᵖ) (z : T.V.obj.obj Q),
        HEq (((Pseudofunctor.StrongTrans.isoApp pt.2.symm ⟨Q⟩).hom.toNatTrans).app
          (ULift.up (Discrete.mk z))) ((EtaleSiteHom.α f Q z).hom)) →
    ∀ i j, l (etaleSectionPullbackPub W'.toSource hX hU Y₂ Z T pt (y' i))
      (B.carrier.val.map sq.pointMap.op (b₀ j)) = if i = j then 1 else 0 := by
  intro g Y₂ R Z hU RU η pull trivialChart opensSite T ρ τ L
  let : Module Γ(W'.U, ⊤) L := Module.compHom L τ
  let H := inducedEtaleRingedToposMorphism g hX hX
  let F := Sheaf.modulePullback R R H
  let P₂ : GlobalTwoTermPresentation X hX ((dmStackDerivedPullback g hX hX).obj K) :=
    { neg := Y₂
      zero := F.obj P.zero
      differential := F.map P.differential
      neg_locallyFree := modulePullback_preserves_isFiniteLocallyFree H P.neg_locallyFree
      zero_locallyFree := modulePullback_preserves_isFiniteLocallyFree H P.zero_locallyFree
      iso := pullbackPresentationIso g hX hX P }
  let B₂ := stackFiniteLocallyFree_pullback g B
  let dual₂ := dualTermIso hX hX g B P.neg P.neg_locallyFree dual
  obtain ⟨a, ha, he⟩ := coneSpecialization_chartPairing hX P₂ B₂ dual₂ W'
  obtain ⟨c, hc⟩ := coneSpecialization_topPairing hX P W'
    (Module.Dual Γ(W'.U, ⊤) (B₂.carrier.val.obj (op W'.point))) a ha
  refine ⟨c, ?_⟩
  intro W sq n b₀ Z₁ ub y hub hy u y' pt hp i j
  obtain ⟨t, hv, hval⟩ := EmbeddingChartMorphism.chartDualSection_pullback hX hX P B dual sq (ub j)
  have eval := hval (y i)
  rw [hy] at eval
  have key := he (y' i) t (if i = j then 1 else 0) (by
    refine eval.trans ?_
    rw [chartRingSection_eq]
    let r : Γ(W'.U, ⊤) →+* (ringCatSheaf R).obj.obj (op Z) :=
      ((toSheafify (etaleTopology X.toSchPseudofunctor)
        (structurePresheaf X.toSchPseudofunctor)).app (op Z)).hom.comp
          (representedGlobalSectionsEvaluation W'.U).symm.toRingHom
    change _ = r (if i = j then 1 else 0)
    by_cases h : i = j
    · subst j
      simp
      exact (map_one r).symm
    · simp [h, Ne.symm h]
      exact (map_zero r).symm)
  rw [hub] at hv
  rw [hv] at key
  exact (congrArg (fun m : Module.Dual Γ(W'.U, ⊤) (B₂.carrier.val.obj (op W'.point)) =>
    m (B.carrier.val.map sq.pointMap.op (b₀ j))) (hc pt hp (y' i))).trans key


end HodgeAtoms.Stack
