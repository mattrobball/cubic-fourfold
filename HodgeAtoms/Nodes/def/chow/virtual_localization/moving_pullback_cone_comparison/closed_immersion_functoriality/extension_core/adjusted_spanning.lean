module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.adjusted_rep
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.second_tangent
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.frame_span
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


open DerivedCategory
attribute [local irreducible] Sheaf.modulePullback in
-- The basis and section evaluation require the chart point module and Over
-- category instances to be inferred through the point and site projections.
set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- The adjusted chain map yields one epic representative, its two strict
equations, a spanning conormal frame and its tangent data. -/
theorem coneSpecialization_adjustedSpanning
    {K : Type} [Field K] {X S : StackOver (Spec (CommRingCat.of K))} {b : ℤ}
    (hX : IsSeparatedDMFiniteType X) (hS : SmoothAlgebraicStackOfDimension S b)
    (p : StackOver.Hom X S)
    (E : RelativePerfectObstructionTheory p.left hX.1 hS.1) {r₁ r₀ : ℕ}
    (H : BehrendFantechiConeWitness hX hS p E r₁ r₀)
    (κ : double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
      (E.resolution.d (-1) 0) (by decide) ≅ E.resolution)
    (W : RelativeConeEmbeddingChart p.left) [IsAffine W.U] [IsAffine W.P]
    (s : W.P ⟶ Spec (.of K)) (hd : SmoothOfRelativeDimension (b + (r₀ : ℤ)).toNat s)
    (hpos : 0 ≤ b + (r₀ : ℤ))
    (hκ : κ.hom.f (-1) = (doubleXIso₀ (E.resolution.d (-1) 0)
      (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) (by decide)).hom) :
    let P : GlobalTwoTermPresentation X.X hX.1 (DerivedCategory.Q.obj E.resolution) :=
      RingedSiteGlobalTwoTermPresentation.mk
        (R := ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))
        (E := DerivedCategory.Q.obj E.resolution) _ _ (E.resolution.d (-1) 0)
        E.finiteLocallyFreeMinusOne E.finiteLocallyFreeZero (DerivedCategory.Q.mapIso κ)
    let R := structureSheafCommRing X.X.toSchPseudofunctor
    let Z := (normalSheafChartEtaleObject W).object
  let hU : IsDeligneMumford (schemeStack W.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W.U)
  let hP : IsDeligneMumford (schemeStack W.P) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W.P)
  let RU := structureSheafCommRing (schemeStack W.U).toSchPseudofunctor
  let η : Sheaf.RingedToposMorphism R RU := inducedEtaleRingedToposMorphism W.toSource hX.1 hU
  let pull : Mod(X.X.toSchPseudofunctor) ⥤ Mod((schemeStack W.U).toSchPseudofunctor) := Sheaf.modulePullback R RU η
  let D := dmStackDerivedPullback W.toSource hX.1 hU
  letI : pull.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R RU η).choose
  ∀ (M : Mod((schemeStack W.U).toSchPseudofunctor))
    (modelM : uliftModulePresheaf.{1} W.U.ringCatSheaf.obj ((Scheme.Modules.pullback W.i).obj W.i.ker.sheaf).val ≅
      schemeEtaleZariskiModulePresheaf W.U M)
    (I : RelativeDmCotangentPresentation (schemeStackMap W.i))
    (closed : (DerivedCategory.TStructure.t.truncGE (-1)).obj (I.cotangentObject hU hP.isAlgebraicStack) ≅
      ((DerivedCategory.singleFunctor _ 0).obj M)⟦(1 : ℤ)⟧)
    (_ : isChartConormalEnd W.i I M modelM closed),
    let A := pull.mapHomologicalComplex (ComplexShape.up ℤ)
    let T := CochainComplex.singleFunctor Mod((schemeStack W.U).toSchPseudofunctor) (-1)
    let δ := (RelativeDmCotangentDescent hX.1 hU hS.1 hP.isAlgebraicStack p.left (schemeStackMap W.i)
      W.toSource W.toTarget W.overTarget.symm E.presentation I).val ≫ conormalTruncationMap closed
    ∀ (ι : Q ⋙ D ≅ A ⋙ Q) (_ : ι.hom = Sheaf.ringedToposPullbackCochainComparison R RU η)
      {K₁ : CochainComplex Mod(X.X.toSchPseudofunctor) ℤ}
      (f : K₁ ⟶ E.resolution) {P₁ C : Mod(X.X.toSchPseudofunctor)}
      (g : E.resolution.X (-1) ⟶ P₁)
      (hg : ∀ n, (ComplexShape.up ℤ).Rel n (-1) → (A.obj E.resolution).d n (-1) ≫ pull.map g = 0)
      (m : P₁ ⟶ C) [Epi (pull.map (g ≫ m))]
      {I₁ : Mod((schemeStack W.U).toSchPseudofunctor)} (i : I₁ ⟶ M) (q : M ⟶ pull.obj C)
      (wq : i ≫ q = 0) (_ : (ShortComplex.mk i q wq).Exact)
      (u : A.obj K₁ ⟶ T.obj I₁) (v v' : A.obj E.resolution ⟶ T.obj M)
      (_ : Q.map v = (ι.app E.resolution).inv ≫ D.map E.morphism ≫ δ ≫
        (singleFunctorIsoCompQ _ (-1)).hom.app M)
      (_ : Nonempty (Homotopy v' v))
      (_ : Epi (u.f (-1) ≫ (singleObjXSelf (ComplexShape.up ℤ) (-1) I₁).hom))
      (_ : A.map f ≫ v' = u ≫ T.map i)
      (_ : v' ≫ T.map q = mkHomToSingle (pull.map g) hg ≫ T.map (pull.map m)),
    letI := W.isClosedImmersion
    ∀ {n l : ℕ} (y : Fin n ⊕ Fin l → (E.resolution.X (-1)).val.obj (op Z))
      (B : Module.Basis (Fin n ⊕ Fin l) Γ(W.U, ⊤) (H.M₁.carrier.val.obj (op W.point)))
      (ub : Fin n ⊕ Fin l → ModuleCat.sectionsSubmodule (etaleSectionsFunctor H.M₁.carrier Z))
      (_ : ∀ i, (ub i).1 (Functor.elementsMk Z.V.obj (op W.U) (𝟙 W.U)) = B i)
      (_ : ∀ i h, evaluateSheafDualSection R (E.resolution.X (-1)) Z
        (y h) (H.dualIso₁.hom.val.app (op Z) (stackFiniteLocallyFree_toEtaleSection H.M₁ (op Z) (ub i))) =
          if i = h then 1 else 0),
    let idx := (finSumFinEquiv (m := n) (n := l)).symm
    ∃ γ : pull.obj P.neg ⟶ M, Epi γ ∧
      pull.map (f.f (-1)) ≫ γ = (u.f (-1) ≫ (singleObjXSelf (ComplexShape.up ℤ) (-1) I₁).hom) ≫ i ∧
      γ ≫ q = pull.map (g ≫ m) ∧
    ∃ (w : P.neg.val.obj (op Z) → Γ(W.i.conormal.obj, ⊤)),
    Submodule.span Γ(W.U, ⊤) (Set.range fun i => w (y i)) = ⊤ ∧
    IsConormalFrame hX.1 hS.1 E.presentation (E.resolution.d (-1) 0)
      ((DerivedCategory.Q.mapIso κ).hom ≫ E.morphism) H.M₁ H.dualIso₁ W (fun i => w (y (idx i))) (fun i => B (idx i)) ∧
    (∃ (atlas : SmoothAtlas S.X.toSchPseudofunctor) (Ω : QuasicoherentSheaf W.U)
      (diff : W.i.conormal.obj ⟶ Ω.obj),
      IsChartCotangentDifferential hS.1 atlas W Ω.obj diff ∧
    ∀ (z : X.X.toSchPseudofunctor.CoGrothendieck) (ψ : z ⟶ W.point) [IsAffine z.base],
      let T := Over.mk (W.pointBase ψ)
      let O := (ringCatSheaf (StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor X.X.isGroupoid)).obj.obj (op z)
      let F := fun u : Fin (n+l) → Γ(T.left, ⊤) => ∑ i, (show O from u i) •
        (show H.M₁.carrier.val.obj (op z) from H.M₁.carrier.val.map ψ.op (B (idx i)))
      ∀ b, ∃ v : (Scheme.Modules.pullback T.hom).obj Ω.obj ⟶ 𝟙_ T.left.Modules,
        H.δ.val.app (op z) b = F (fun i =>
          ((Scheme.Modules.pullback T.hom).map diff ≫ v).app ⊤
            (T.hom.pullbackSections W.i.conormal.obj ⊤ (w (y (idx i)))))) ∧
  let trivialChart := ((schemeEtaleComparisonFunctor W.U).obj (Scheme.Etale.mk (𝟙 W.U))).object
  let opensSite := zariskiRestrictionSiteFunctor (schemeStack W.U).toSchPseudofunctor W.U trivialChart.v trivialChart.isEtale
  let opens : W.U.Opens ≌ AsSmall.{1} W.U.Opens := AsSmall.equiv
  let eps := SchemeEtaleZariski.etaleZariskiRingedToposMorphism W.U
  let uD := eqToIso (Sheaf.moduleDirectImage_comp_underlying eps)
  ∃ (pt : (sectionPairPresheaf W.toSource Z hX.1 hU).obj (op (opensSite.obj ⊤))),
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
  intro P R Z hU hP RU η pull D M modelM I closed hend A T δ ι hι K₁ f P₁ C g hg m he I₁ i q wq ex u v v' hv hom hu hf hq n l y B ub hub hpair idx
  have : pull.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R RU η).choose
  have h := coneSpecialization_adjustedEpi (F := pull) f g hg m i q wq ex u v' hu hf hq
  let γ := v'.f (-1) ≫ (singleObjXSelf (ComplexShape.up ℤ) (-1) M).hom
  refine ⟨γ,h.1,h.2.1,h.2.2,?_⟩
  have hr := coneSpecialization_adjustedRep ι hι κ E.morphism δ hv hom
  dsimp only at hr
  rw [hκ] at hr
  have ht := coneSpecialization_secondTangent hX hS p E H κ W s hd hpos M modelM I closed γ hend hr h.1 y B ub hub hpair
  refine ht.elim fun w zz => zz.elim fun hw zz => zz.elim fun tan zz =>
    zz.elim fun pt zz => zz.elim fun hp ev => ?_
  exact ⟨w,coneSpecialization_frameSpan hX hS p E H κ W M modelM I closed γ hend hr h.1
    y B ub hub hpair w pt hp ev,hw,tan,pt,hp,ev⟩
end HodgeAtoms.Stack
