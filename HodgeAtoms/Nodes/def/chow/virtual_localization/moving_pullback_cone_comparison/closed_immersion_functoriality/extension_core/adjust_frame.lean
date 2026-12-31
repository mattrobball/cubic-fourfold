module
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.apply_adjustment
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.coherent_quotient_epi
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


open DerivedCategory CochainComplex
attribute [local irreducible] inducedEtaleRingedToposMorphism structureSheafCommRing
attribute [local irreducible] Sheaf.modulePullback in
-- The section module and Over Z instances require unfolding the point and site projections.
set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- A coherent cone over the given projection allows the global adjustment
to be applied to this affine chart, preserving the two blocks of sections. -/
theorem coneSpecialization_adjustFrame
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
      (m : P₁ ⟶ C) (_ : Epi g) (_ : Epi m)
      {I₁ : Mod((schemeStack W.U).toSchPseudofunctor)} (i : I₁ ⟶ M) (q : M ⟶ pull.obj C)
      (wq : i ≫ q = 0) (_ : (ShortComplex.mk i q wq).Exact)
      (u : A.obj K₁ ⟶ T.obj I₁)
      (_ : Epi (u.f (-1) ≫ (singleObjXSelf (ComplexShape.up ℤ) (-1) I₁).hom))
      {Y : CochainComplex Mod(X.X.toSchPseudofunctor) ℤ}
      (θ : Q.obj Y ≅ E.presentation.cotangentObject hX.1 hS.1)
      {X₀ : CochainComplex Mod(X.X.toSchPseudofunctor) ℤ}
      (d₀ : X₀ ⟶ Y) (a₀ : Q.obj K₁ ⟶ Q.obj X₀)
      (ρ : Q.obj (mappingCone d₀) ⟶ (DerivedCategory.singleFunctor _ (-1)).obj C)
      [D.CommShift ℤ] [D.IsTriangulated]
      (_ : ∀ (Z : DerivedCategory (DifferentialStackModules X.X)) (n : ℤ), Z.IsLE n → (D.obj Z).IsLE n)
      (_adj :
        ∀ {B' : Type 2} [Category.{1} B'] [Abelian B'] [HasDerivedCategory.{1} B']
          [IsGrothendieckAbelian.{1} B']
          (F : DifferentialStackModules X.X ⥤ B') [F.Additive]
          (G : DerivedCategory (DifferentialStackModules X.X) ⥤ DerivedCategory B')
          [G.CommShift ℤ] [G.IsTriangulated]
          (_ : ∀ (Z : DerivedCategory (DifferentialStackModules X.X)) (n : ℤ), Z.IsLE n → (G.obj Z).IsLE n)
          (ι : Q ⋙ G ≅ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
          {I J : B'} (i : I ⟶ J) (q₁ : J ⟶ F.obj C),
          let R := F.mapHomologicalComplex (ComplexShape.up ℤ)
          let e := ι.app (mappingCone d₀) ≪≫ DerivedCategory.Q.mapIso (mappingCone.mapHomologicalComplexIso d₀ F)
          let S := CochainComplex.singleFunctor B' (-1)
          let j := HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) (-1)
          let z := G.mapIso ((DerivedCategory.singleFunctorIsoCompQ (DifferentialStackModules X.X) (-1)).app C) ≪≫
            ι.app ((CochainComplex.singleFunctor (DifferentialStackModules X.X) (-1)).obj C) ≪≫ DerivedCategory.Q.mapIso (j.app C)
          ∀ {A B₁ D}, CoherentConeMap (R.map d₀) (S.map i) A B₁ D →
            ∀ (w' : S.map i ≫ S.map q₁ = 0),
            D ≫ DerivedCategory.Q.map (mappingCone.descShortComplex (ShortComplex.mk (S.map i) (S.map q₁) w')) =
              e.inv ≫ G.map ρ ≫ z.hom →
            ∀ (u : R.obj K₁ ⟶ S.obj I) (v : R.obj E.resolution ⟶ S.obj J),
              DerivedCategory.Q.map u = (ι.app K₁).inv ≫ G.map a₀ ≫ (ι.app X₀).hom ≫ A →
              DerivedCategory.Q.map v = (ι.app E.resolution).inv ≫ G.map (E.morphism ≫ θ.inv) ≫ (ι.app Y).hom ≫ B₁ →
              ∃ (hg' : ∀ n, (ComplexShape.up ℤ).Rel n (-1) → (R.obj E.resolution).d n (-1) ≫ F.map g = 0)
                (v' : R.obj E.resolution ⟶ S.obj J), Nonempty (Homotopy v' v) ∧ R.map f ≫ v' = u ≫ S.map i ∧
                v' ≫ S.map q₁ = HomologicalComplex.mkHomToSingle (F.map g) hg' ≫ S.map (F.map m)),
      let Q₂ : CochainComplex (DifferentialStackModules (schemeStack W.U)) ℤ ⥤ DerivedCategory (DifferentialStackModules (schemeStack W.U)) := DerivedCategory.Q
      let e := ι.app (mappingCone d₀) ≪≫ Q₂.mapIso (mappingCone.mapHomologicalComplexIso d₀ pull)
      let j := HomologicalComplex.singleMapHomologicalComplex pull (ComplexShape.up ℤ) (-1)
      let z := D.mapIso ((singleFunctorIsoCompQ _ (-1)).app C) ≪≫
        ι.app ((CochainComplex.singleFunctor _ (-1)).obj C) ≪≫ Q₂.mapIso (j.app C)
      let b₀ := (ι.app Y).inv ≫ D.map θ.hom ≫ δ ≫ (singleFunctorIsoCompQ _ (-1)).hom.app M
      ∀ {a c}, CoherentConeMap (A.map d₀) (T.map i) a b₀ c →
        ∀ (w' : T.map i ≫ T.map q = 0),
        c ≫ Q₂.map (mappingCone.descShortComplex (ShortComplex.mk (T.map i) (T.map q) w')) =
            e.inv ≫ D.map ρ ≫ z.hom →
        Q₂.map u = (ι.app K₁).inv ≫ D.map a₀ ≫ (ι.app X₀).hom ≫ a →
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
  intro P R Z hU hP RU η pull D M modelM I closed hend A T δ ι hι K₁ f P₁ C g m hg₀ hm I₁ i q wq ex u he Y θ X₀ d₀ a₀ ρ cs ht hle adj Q₂ e j z b₀ a c hD w' hp hu
  have : pull.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R RU η).choose
  have specialized := adj (B' := DifferentialStackModules (schemeStack W.U)) pull D hle ι i q hD w' hp u
  intro n l
  exact coneSpecialization_applyAdjustment (n := n) (l := l) hX hS p E H κ W s hd hpos hκ M modelM I closed hend ι hι
    f g m hg₀ hm i q wq ex u he θ _ _ hu
    specialized
end HodgeAtoms.Stack
