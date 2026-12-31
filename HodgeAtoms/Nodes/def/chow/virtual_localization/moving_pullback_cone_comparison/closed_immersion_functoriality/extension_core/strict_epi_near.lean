module
import HodgeAtoms.Nodes.def.chow.virtual_localization.rank_locus.restriction.chart_exists
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.strict_near
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.strict_matched
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.strict_given
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.epi_representative
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HomologicalComplex

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "Mod(" X ")" => SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X))

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks

attribute [local irreducible] Sheaf.moduleDirectImage
-- Without local unfolding Lean cannot infer the category on Over Z or the derived category of étale modules.
set_option backward.isDefEq.respectTransparency false in
theorem coneSpecialization_strictEpiNear
    {K : Type} [Field K] {X S : StackOver (Spec (CommRingCat.of K))} {b : ℤ}
    (hX : IsSeparatedDMFiniteType X) (hS : SmoothAlgebraicStackOfDimension S b)
    (p : StackOver.Hom X S)
    (E : RelativePerfectObstructionTheory p.left hX.1 hS.1) {r₁ r₀ : ℕ}
    (H : BehrendFantechiConeWitness hX hS p E r₁ r₀)
    (κ : double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
      (E.resolution.d (-1) 0) (by decide) ≅ E.resolution)
    (ξ : StackPoints X.X) :
    let P : GlobalTwoTermPresentation X.X hX.1 (DerivedCategory.Q.obj E.resolution) :=
      RingedSiteGlobalTwoTermPresentation.mk
        (R := ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))
        (E := DerivedCategory.Q.obj E.resolution) _ _ (E.resolution.d (-1) 0)
        E.finiteLocallyFreeMinusOne E.finiteLocallyFreeZero (DerivedCategory.Q.mapIso κ)
    ∃ (C : RelativeConeEmbeddingChart p.left) (y : C.U),
      StackPoints.ofScheme C.toSource y = ξ ∧ IsAffine C.U ∧ IsAffine C.P ∧
      ∀ (V : C.U.Opens), y ∈ V →
    ∃ (W : RelativeConeEmbeddingChart p.left) (x : W.U),
      (∃ t : W.point ⟶ C.point, Etale t.base ∧ t.base x = y ∧ Set.range t.base ⊆ V) ∧
      StackPoints.ofScheme W.toSource x = ξ ∧ IsAffine W.U ∧ IsAffine W.P ∧
      AlgebraicGeometry.IsIntegral W.P ∧ 0 ≤ b + (r₀ : ℤ) ∧ (∃ (s : W.P ⟶ Spec (.of K)),
        W.toTarget.vcomp S.toBase = schemeStackMap s ∧
        SmoothOfRelativeDimension (b + (r₀ : ℤ)).toNat s) ∧
    letI := W.isClosedImmersion
    let R := structureSheafCommRing X.X.toSchPseudofunctor
    let Z := (normalSheafChartEtaleObject W).object
    ∃ (atlas : SmoothAtlas S.X.toSchPseudofunctor) (Ω : QuasicoherentSheaf W.U)
      (diff : W.i.conormal.obj ⟶ Ω.obj)
      (k : R.obj.obj (op Z) ≃+* Γ(W.U, ⊤))
      (a₀ : P.zero.val.obj (op Z) ≃+ Γ(Ω.obj, ⊤))
      (w : P.neg.val.obj (op Z) → Γ(W.i.conormal.obj, ⊤)),
      IsChartCotangentDifferential hS.1 atlas W Ω.obj diff ∧
      (∀ r, k.symm r = chartRingSection X.X Z ((representedGlobalSectionsEvaluation W.U).symm r)) ∧
      (∀ (r : R.obj.obj (op Z)) t, a₀ (r • t) = k r • a₀ t) ∧
      (∀ t, a₀ (P.differential.val.app (op Z) t) = Scheme.Modules.Hom.app diff ⊤ (w t)) ∧
  let hU : IsDeligneMumford (schemeStack W.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W.U)
  let hP : IsDeligneMumford (schemeStack W.P) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W.P)
  let RU := structureSheafCommRing (schemeStack W.U).toSchPseudofunctor
  let η : Sheaf.RingedToposMorphism R RU := inducedEtaleRingedToposMorphism W.toSource hX.1 hU
  let pull : Mod(X.X.toSchPseudofunctor) ⥤ Mod((schemeStack W.U).toSchPseudofunctor) := Sheaf.modulePullback R RU η
  let D := dmStackDerivedPullback W.toSource hX.1 hU
  letI : pull.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R RU η).choose
  let trivialChart := ((schemeEtaleComparisonFunctor W.U).obj (Scheme.Etale.mk (𝟙 W.U))).object
  let opensSite := zariskiRestrictionSiteFunctor (schemeStack W.U).toSchPseudofunctor W.U trivialChart.v trivialChart.isEtale
  let opens : W.U.Opens ≌ AsSmall.{1} W.U.Opens := AsSmall.equiv
  let eps := SchemeEtaleZariski.etaleZariskiRingedToposMorphism W.U
  let uD := eqToIso (Sheaf.moduleDirectImage_comp_underlying eps)
  ∃ (M : Mod((schemeStack W.U).toSchPseudofunctor))
    (modelM : uliftModulePresheaf.{1} W.U.ringCatSheaf.obj ((Scheme.Modules.pullback W.i).obj W.i.ker.sheaf).val ≅
      schemeEtaleZariskiModulePresheaf W.U M)
    (I : RelativeDmCotangentPresentation (schemeStackMap W.i))
    (closed : (DerivedCategory.TStructure.t.truncGE (-1)).obj (I.cotangentObject hU hP.isAlgebraicStack) ≅
      ((DerivedCategory.singleFunctor _ 0).obj M)⟦(1 : ℤ)⟧)
    (γ : pull.obj P.neg ⟶ M)
    (pt : (sectionPairPresheaf W.toSource Z hX.1 hU).obj (op (opensSite.obj ⊤))),
    Epi γ ∧ isChartConormalEnd W.i I M modelM closed ∧
    RepresentsInDegree pull D (Sheaf.ringedToposPullbackCochainComparison R RU η) (-1)
      (double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) P.differential (by decide)) M
      (D.map (P.iso.hom ≫ E.morphism) ≫ (RelativeDmCotangentDescent hX.1 hU hS.1 hP.isAlgebraicStack p.left (schemeStackMap W.i)
        W.toSource W.toTarget W.overTarget.symm E.presentation I).val ≫ conormalTruncationMap closed)
      (pull.map (doubleXIso₀ P.differential (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)).hom ≫ γ) ∧
    (∃ f : ((sliceChartFunctor hX.1 Z).obj (opensSite.obj ⊤)).left ⟶ Z,
      f = ((sliceChartFunctor hX.1 Z).obj (opensSite.obj ⊤)).hom ∧ pt.1 = EtaleSiteHom.φ f ∧
      ∀ (Q : Scheme.{0}ᵒᵖ) (z : (opensSite.obj ⊤).V.obj.obj Q),
        HEq (((Pseudofunctor.StrongTrans.isoApp pt.2.symm ⟨Q⟩).hom.toNatTrans).app
          (ULift.up (Discrete.mk z))) ((EtaleSiteHom.α f Q z).hom)) ∧
    (∀ t, γ.val.app (op (opensSite.obj ⊤))
        (etaleSectionPullbackPub W.toSource hX.1 hU P.neg Z (opensSite.obj ⊤) pt t) =
      (uD.hom.app M).hom.app (op (opens.functor.obj ⊤)) (modelM.hom.app (op ⊤) (ULift.up
        (letI := W.isClosedImmersion; Scheme.Modules.Hom.app W.i.conormalObjIsoPullbackKer.hom ⊤ (w t)))))

  := by
  intro P
  obtain ⟨C,y,hy,hU,hP,hI,s,hs,hd,hpos⟩ := coneSpecialization_minimalAmbient hX hS p E H ξ
  refine ⟨C,y,hy,hU,hP,?_⟩
  intro V hV
  obtain ⟨W,x,htest,hx,ha,hb,hc,⟨t,ht,hdt⟩,hrep⟩ :=
    coneSpecialization_epiNear hX hS p E H κ C y s hs hd hpos V hV
  refine ⟨W,x,htest,hx.trans hy,ha,hb,hc,hpos,⟨t,ht,hdt⟩,?_⟩
  dsimp only at hrep
  refine hrep.2.elim fun M hm => hm.elim fun modelM hm => hm.elim fun I hm =>
    hm.elim fun closed hm => hm.elim fun γ hγ => ?_
  have h := coneSpecialization_strictGiven hX hS p E H κ W t hdt hpos M modelM I closed γ hγ.1 hγ.2.1 hγ.2.2
  dsimp only at h
  refine h.elim fun atlas h => h.elim fun Ω h => h.elim fun diff h => h.elim fun k h =>
    h.elim fun a₀ h => h.elim fun w h => h.2.2.2.2.elim fun pt hp => ?_
  exact ⟨atlas,Ω,diff,k,a₀,w,h.1,h.2.1,h.2.2.1,h.2.2.2.1,M,modelM,I,closed,γ,pt,hγ.2.2,hγ.1,hγ.2.1,hp⟩
end HodgeAtoms.Stack
