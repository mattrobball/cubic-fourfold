module
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.strict_epi_near
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.strict_matched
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
-- The section modules over Γ(W.U, ⊤) and Γ(a.base, ⊤) need unfolding of the chart rings for instance search.
set_option backward.isDefEq.respectTransparency false in
/-- A strict representative through the projected point admits bases on both
ends of the bundle extension, including after restriction to the closed chart. -/
theorem coneSpecialization_strictEpiBases
    {K : Type} [Field K] {X S : StackOver (Spec (CommRingCat.of K))} {b : ℤ}
    (hX : IsSeparatedDMFiniteType X) (hS : SmoothAlgebraicStackOfDimension S b)
    (p : StackOver.Hom X S)
    (E : RelativePerfectObstructionTheory p.left hX.1 hS.1) {r₁ r₀ : ℕ}
    (H : BehrendFantechiConeWitness hX hS p E r₁ r₀)
    (κ : double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
      (E.resolution.d (-1) 0) (by decide) ≅ E.resolution)
    {F : StackInGroupoids.{0}} {q : F.toSchPseudofunctor ⟶ S.X.toSchPseudofunctor}
    {f : F.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor}
    (hf : IsClosedImmersion f) (e : f ≫ p.left ≅ q ≫ 𝟙 S.X.toSchPseudofunctor)
    (U : StackFiniteLocallyFreeModule F) (η₀ : StackPoints F) :
    let P : GlobalTwoTermPresentation X.X hX.1 (DerivedCategory.Q.obj E.resolution) :=
      RingedSiteGlobalTwoTermPresentation.mk
        (R := ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))
        (E := DerivedCategory.Q.obj E.resolution) _ _ (E.resolution.d (-1) 0)
        E.finiteLocallyFreeMinusOne E.finiteLocallyFreeZero (DerivedCategory.Q.mapIso κ)
    ∃ (W : RelativeConeEmbeddingChart p.left) (x : W.U) (n l : ℕ)
      (_ : Module.Basis (Fin n) Γ(W.U, ⊤) (H.M₁.carrier.val.obj (op W.point))),
      (∀ {a : F.toSchPseudofunctor.CoGrothendieck}
        (_ : (Pseudofunctor.CoGrothendieck.map f).obj a ⟶ W.point),
        Nonempty (Module.Basis (Fin l) Γ(a.base, ⊤) (U.carrier.val.obj (op a)))) ∧
      StackPoints.ofScheme W.toSource x = stackPointsMap f η₀ ∧ IsAffine W.U ∧ IsAffine W.P ∧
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
  obtain ⟨C,y,hy,_,_,near⟩ := coneSpecialization_strictEpiNear hX hS p E H κ (stackPointsMap f η₀)
  exact coneSpecialization_strictMatched (X := X.X) (F := F) (S := S.X) (p := p.left)
    (f := f) (q := q) hf e H.M₁ U η₀ C y hy near
end HodgeAtoms.Stack
