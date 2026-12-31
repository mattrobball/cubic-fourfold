module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.strict_given
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.strict_frame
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

-- Instance synthesis must identify the small étale modules and the point ring
-- through the chart projections when elaborating the basis and evaluation.
set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
attribute [local irreducible] Sheaf.modulePullback in
/-- Use the given epic representative for both the conormal frame and
the tangent condition, with values on all sections retained. -/
theorem coneSpecialization_secondTangent
    {K : Type} [Field K] {X S : StackOver (Spec (CommRingCat.of K))} {b : ℤ}
    (hX : IsSeparatedDMFiniteType X) (hS : SmoothAlgebraicStackOfDimension S b)
    (p : StackOver.Hom X S)
    (E : RelativePerfectObstructionTheory p.left hX.1 hS.1) {r₁ r₀ : ℕ}
    (H : BehrendFantechiConeWitness hX hS p E r₁ r₀)
    (κ : double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
      (E.resolution.d (-1) 0) (by decide) ≅ E.resolution)
    (W : RelativeConeEmbeddingChart p.left) [IsAffine W.U] [IsAffine W.P]
    (s : W.P ⟶ Spec (.of K)) (hd : SmoothOfRelativeDimension (b + (r₀ : ℤ)).toNat s)
    (hpos : 0 ≤ b + (r₀ : ℤ)) :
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
    (γ : pull.obj P.neg ⟶ M),
    isChartConormalEnd W.i I M modelM closed →
    RepresentsInDegree pull D (Sheaf.ringedToposPullbackCochainComparison R RU η) (-1)
      (double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) P.differential (by decide)) M
      (D.map (P.iso.hom ≫ E.morphism) ≫ (RelativeDmCotangentDescent hX.1 hU hS.1 hP.isAlgebraicStack p.left (schemeStackMap W.i)
        W.toSource W.toTarget W.overTarget.symm E.presentation I).val ≫ conormalTruncationMap closed)
      (pull.map (doubleXIso₀ P.differential (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)).hom ≫ γ) →
    Epi γ →
    letI := W.isClosedImmersion
    ∀ {n l : ℕ} (y : Fin n ⊕ Fin l → (E.resolution.X (-1)).val.obj (op Z))
      (B : Module.Basis (Fin n ⊕ Fin l) Γ(W.U, ⊤) (H.M₁.carrier.val.obj (op W.point)))
      (ub : Fin n ⊕ Fin l → ModuleCat.sectionsSubmodule (etaleSectionsFunctor H.M₁.carrier Z))
      (_ : ∀ i, (ub i).1 (Functor.elementsMk Z.V.obj (op W.U) (𝟙 W.U)) = B i)
      (_ : ∀ i h, evaluateSheafDualSection R (E.resolution.X (-1)) Z
        (y h) (H.dualIso₁.hom.val.app (op Z) (stackFiniteLocallyFree_toEtaleSection H.M₁ (op Z) (ub i))) =
          if i = h then 1 else 0),
    let idx := (finSumFinEquiv (m := n) (n := l)).symm
    ∃ (w : P.neg.val.obj (op Z) → Γ(W.i.conormal.obj, ⊤)),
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
  intro P R Z hU hP RU η pull D M modelM I closed γ hend hrep hepi n l y B ub hub hpair idx
  refine (coneSpecialization_strictGiven hX hS p E H κ W s hd hpos M modelM I closed γ hend hrep hepi).elim fun atlas h =>
    h.elim fun Ω h => h.elim fun diff h => h.elim fun k h => h.elim fun a₀ h => h.elim fun w h => ?_
  have hdiff := h.1
  have hk := h.2.1
  have ha₀ := h.2.2.1
  have hw := h.2.2.2.1
  refine h.2.2.2.2.elim fun pt e => ?_
  have hpt := e.1
  have ev := e.2
  have pair := coneSpecialization_strictFrame hX hS p E H κ W Ω diff k a₀ w hk ha₀ hw
    ⟨M,modelM,I,closed,γ,pt,hend,hrep,hpt,ev⟩ (fun i => y (idx i)) (B.reindex idx.symm)
      (fun i => ub (idx i)) (by intro i; simpa using hub (idx i))
      (by intro i j; simpa using hpair (idx i) (idx j))
  refine ⟨w,?_,⟨atlas,Ω,diff,hdiff,?_⟩,pt,hpt,ev⟩
  · simpa only [Module.Basis.coe_reindex, Function.comp_def, Equiv.symm_symm] using pair.1
  · simpa only [Module.Basis.reindex_apply, Equiv.symm_symm] using pair.2
end HodgeAtoms.Stack
