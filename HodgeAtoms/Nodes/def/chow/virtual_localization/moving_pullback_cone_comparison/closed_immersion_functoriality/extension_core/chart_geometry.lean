module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.match_local
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.frame_sum_model
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.choose_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.apply_q
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.conormal_chart
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.conormal_map
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.mu_iso
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.pull_embedding
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.projection_mate
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.closed_end
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.representative_neighborhood
public import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.bundle_open_complement_equiv_scheme
public import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.chart_projection
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.chart_le
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.chart_model
public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pretriangulated
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option autoImplicit false
attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks
attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback
open TauCeti.AlgebraicGeometry.Spaces CochainComplex DerivedCategory HomologicalComplex CategoryTheory.Limits
attribute [local irreducible] inducedEtaleRingedToposMorphism structureSheafCommRing

open Opposite Bicategory
open TauCeti.SheafOfModules (ringCatSheaf)
attribute [local instance] CategoryTheory.uliftCategory
set_option quotPrecheck false in
local notation "sm(" f ")" => (show (schemeStack _).toSchPseudofunctor ⟶ (schemeStack _).toSchPseudofunctor from HodgeAtoms.schemeStackMap f)

set_option quotPrecheck false in
local notation "ev" W:arg F:arg => Cat.Hom.toFunctor ((F).app ⟨W⟩)
local notation "cell" W:arg e:arg => Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨W⟩)

set_option cleanup.letToHave false in
/-- The closed chart has one exact conormal row with the derived cone comparison
and the section formulas on both ends. -/
theorem coneSpecialization_chartGeometry {X F S : StackInGroupoids.{0}}
    {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {q : F.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {w : F.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (hM : IsDeligneMumford X) (hW : IsDeligneMumford F) (hw : Stack.IsClosedImmersion w) (e : w ≫ p ≅ q ≫ 𝟙 S.toSchPseudofunctor)
    (hS : IsAlgebraicStack S) (P : RelativeDmCotangentPresentation p)
    (E : RelativeDmCotangentPresentation q) (Bc : RelativeDmCotangentPresentation q)
    (mc : RelativeDmCotangentPresentationMap P Bc w (𝟙 _) ((e ≪≫ ρ_ q) ≪≫ (ρ_ q).symm))
    (cartc : IsTwoCartesian (A := schemeStack Bc.source.U) (B := F) (C := schemeStack P.source.U)
      (D := X) Bc.source.map (schemeStackMap mc.sourceMap) w P.source.map)
      (hBase : Bc.base = P.base)
    (hmc : mc.baseMap = eqToHom (congrArg SmoothAtlas.U hBase))
    (hec :
    let u₀ : HodgeAtoms.Stack.ofPresheafHom (yoneda.map (𝟙 P.base.U)) ≅ 𝟙 _ :=
      eqToIso (congrArg (fun s => HodgeAtoms.Stack.ofPresheafHom s)
        (yoneda.map_id P.base.U)) ≪≫ Pseudofunctor.ofPresheafMapId (yoneda.obj P.base.U)
    let ep := Bicategory.whiskerRightIso u₀ P.base.map ≪≫ (Bicategory.leftUnitor (a := (schemeStack P.base.U).toSchPseudofunctor) (b := S.toSchPseudofunctor) P.base.map) ≪≫ (Bicategory.rightUnitor (a := (schemeStack P.base.U).toSchPseudofunctor) (b := S.toSchPseudofunctor) P.base.map).symm
    HEq mc.baseComm ep)
    {X₀ Y₀ : CochainComplex (SheafOfModules.{1}
        (ringCatSheaf (structureSheafCommRing F.toSchPseudofunctor))) ℤ}
    (d₀ : X₀ ⟶ Y₀) (ηW : Q.obj X₀ ≅ (dmStackDerivedPullback w hM hW).obj (P.cotangentObject hM hS))
    (yc : Q.obj Y₀ ≅ Bc.cotangentObject hW hS) :
    let Ic : RelativeDmCotangentPresentation w := ⟨P.source,Bc.source,mc.sourceMap,mc.sourceComm,
      etaleCover_of_closedCartesian w hw P.source.map Bc.source.map (schemeStackMap mc.sourceMap) mc.sourceComm cartc⟩
    ∀ (πc : Q.obj (mappingCone d₀) ⟶ Ic.cotangentObject hW hM.isAlgebraicStack),
    RelativeDmCotangentPresentationMap.ConeModel hW hM hS w hw (e ≪≫ ρ_ q) P Bc mc cartc d₀ ηW yc πc →
    let α := (inducedEtaleRingedToposMorphism w hM hW).structureMap
    let SS := DerivedCategory.singleFunctor (DifferentialStackModules F) (-1)
    ∀ (bc : Ic.cotangentObject hW hM.isAlgebraicStack ⟶ SS.obj (dmConormalModule w hM hW))
      (ec : (DerivedCategory.TStructure.t.truncGE (-1)).obj
        (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{1} α)) ≅
        ((DerivedCategory.singleFunctor (DifferentialStackModules F) 0).obj
          (cotangentKernelInQuotientRing.{1} α))⟦(1 : ℤ)⟧),
      IsIso ((DerivedCategory.homologyFunctor (DifferentialStackModules F) (-1)).map bc) →
      isCotangentConormalTruncation.{1} α ec →
      bc ≫ SS.map (eqToHom (dmConormalModule_def w hM hW)) =
        (dmCotangentPresentationIso hW hM w Ic).inv ≫
          eqToHom (dmEtaleCotangentComplex_eq w hW hM) ≫ conormalTruncationMap ec →
    ∀ (A : RelativeConeEmbeddingChart p)
    {Z : Scheme.{0}} (t : StackInGroupoids.Hom (schemeStack Z) F)
      (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
      (iZ : Z ⟶ A.U) (_hiZ : AlgebraicGeometry.IsClosedImmersion iZ)
      (hc : AlgebraicGeometry.IsClosedImmersion (iZ ≫ A.i))
      (ov : (Stack.ofPresheafHom (yoneda.map (iZ ≫ A.i))) ≫ A.toTarget ≅ t ≫ q),
      let A' : RelativeConeEmbeddingChart q := ⟨Z,t,ht,A.P,A.toTarget,A.smooth,iZ ≫ A.i,hc,ov⟩
      ∀ sqZ : EmbeddingChartMorphism (g := w) (i := 𝟙 S.toSchPseudofunctor) e A A',
        sqZ.h = iZ → sqZ.r = 𝟙 A.P →

        IsTwoCartesianWithCell w A.toSource A'.toSource (schemeStackMap sqZ.h) sqZ.c₁ →
        (∀ (ej : sm(sqZ.h) ≫ sm(A.i) ≅ sm(A'.i) ≫ 𝟙 (schemeStack A.P).toSchPseudofunctor)
          (T : Scheme.{0}ᵒᵖ) (z : (schemeStack A'.U).toSchPseudofunctor.obj ⟨T⟩),
          (cell T e).hom.app ((ev T A'.toSource).obj z) ≫ (cell T A'.overTarget.symm).hom.app z =
            (ev T p).map ((cell T sqZ.c₁).hom.app z) ≫
            (cell T A.overTarget.symm).hom.app ((ev T sm(sqZ.h)).obj z) ≫
            (ev T A.toTarget).map ((cell T ej).hom.app z)) →
  let hU₁ := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj A.U)
  let hP₁ := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj A.P)
  let hU₂ := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj A'.U)
  let trivialChart := ((schemeEtaleComparisonFunctor A.U).obj (Scheme.Etale.mk (𝟙 A.U))).object

  let opensSite := zariskiRestrictionSiteFunctor (schemeStack A.U).toSchPseudofunctor A.U trivialChart.v trivialChart.isEtale
  let opens : A.U.Opens ≌ AsSmall.{1} A.U.Opens := AsSmall.equiv
  let eps := SchemeEtaleZariski.etaleZariskiRingedToposMorphism A.U
  let uD := eqToIso (Sheaf.moduleDirectImage_comp_underlying eps)

  let hP₂ : IsDeligneMumford (schemeStack A'.P) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj A'.P)

  let trivialChart₂ := ((schemeEtaleComparisonFunctor A'.U).obj (Scheme.Etale.mk (𝟙 A'.U))).object
  let opensSite₂ := zariskiRestrictionSiteFunctor (schemeStack A'.U).toSchPseudofunctor A'.U trivialChart₂.v trivialChart₂.isEtale
  let opens₂ : A'.U.Opens ≌ AsSmall.{1} A'.U.Opens := AsSmall.equiv
  let eps₂ := SchemeEtaleZariski.etaleZariskiRingedToposMorphism A'.U
  let uD₂ := eqToIso (Sheaf.moduleDirectImage_comp_underlying eps₂)
  let G := inducedEtaleRingedToposMorphism (schemeStackMap sqZ.h) hU₁ hU₂
  let H := Sheaf.modulePullback.{1} _ _ G
  ∀ (M₁ : DifferentialStackModules (schemeStack A.U))
    (model₁ : uliftModulePresheaf.{1} A.U.ringCatSheaf.obj ((Scheme.Modules.pullback A.i).obj A.i.ker.sheaf).val ≅
      schemeEtaleZariskiModulePresheaf A.U M₁)
    (I₁ : RelativeDmCotangentPresentation (schemeStackMap A.i))
    (cl₁ : (DerivedCategory.TStructure.t.truncGE (-1)).obj (I₁.cotangentObject hU₁ hP₁.isAlgebraicStack) ≅
      ((DerivedCategory.singleFunctor _ 0).obj M₁)⟦(1 : ℤ)⟧)
    (M₂ : DifferentialStackModules (schemeStack A'.U))
    (model₂ : uliftModulePresheaf.{1} A'.U.ringCatSheaf.obj ((Scheme.Modules.pullback A'.i).obj A'.i.ker.sheaf).val ≅
      schemeEtaleZariskiModulePresheaf A'.U M₂)
    (I₂ : RelativeDmCotangentPresentation (schemeStackMap A'.i))
    (cl₂ : (DerivedCategory.TStructure.t.truncGE (-1)).obj (I₂.cotangentObject hU₂ hP₂.isAlgebraicStack) ≅
      ((DerivedCategory.singleFunctor _ 0).obj M₂)⟦(1 : ℤ)⟧),
    isChartConormalEnd A.i I₁ M₁ model₁ cl₁ →
    isChartConormalEnd A'.i I₂ M₂ model₂ cl₂ →
  let CW := dmConormalModule w hM hW
  let η₂ := inducedEtaleRingedToposMorphism A'.toSource hW hU₂
  let F₂ := Sheaf.modulePullback.{1} _ _ η₂
  let G₂ := dmStackDerivedPullback A'.toSource hW hU₂
  letI := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso.{1} _ _ η₂).choose
  letI := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso.{1} _ _ G).choose
  let R₂ := F₂.mapHomologicalComplex (ComplexShape.up ℤ)
  let S₂ := CochainComplex.singleFunctor (DifferentialStackModules (schemeStack A'.U)) (-1)
  ∀ (ι : Q ⋙ G₂ ≅ R₂ ⋙ Q), ι.hom = Sheaf.ringedToposPullbackCochainComparison.{1} _ _ η₂ →
  ∃ (i : H.obj M₁ ⟶ M₂) (q₁ : M₂ ⟶ F₂.obj CW) (wq : i ≫ q₁ = 0),
  (ShortComplex.mk i q₁ wq).Exact ∧
  (∀ (v : (sectionPairPresheaf (schemeStackMap sqZ.h) (opensSite.obj ⊤) hU₁ hU₂).obj (op (opensSite₂.obj ⊤)))
      (w : letI := A.isClosedImmersion; Γ(A.i.conormal.obj, ⊤)),
      i.val.app (op (opensSite₂.obj ⊤)) (etaleSectionPullbackPub (schemeStackMap sqZ.h) hU₁ hU₂ M₁
        (opensSite.obj ⊤) (opensSite₂.obj ⊤) v
        ((uD.hom.app M₁).hom.app (op (opens.functor.obj ⊤)) (model₁.hom.app (op ⊤) (ULift.up
        (letI := A.isClosedImmersion; Scheme.Modules.Hom.app A.i.conormalObjIsoPullbackKer.hom ⊤ w))))) =
      (uD₂.hom.app M₂).hom.app (op (opens₂.functor.obj ⊤)) (model₂.hom.app (op ⊤) (ULift.up
        (letI := A'.isClosedImmersion; Scheme.Modules.Hom.app A'.i.conormalObjIsoPullbackKer.hom ⊤ (sqZ.conormalSection w))))) ∧
  (let Oj := opensSite₂.obj ⊤;
  let Zj := (normalSheafChartEtaleObject A').object
  let Tj := normalSheafChartEtaleObject A
  let pj : ((sectionPairFunctor w hM hW).obj Tj.object).obj.obj (Opposite.op Zj) :=
    ⟨AlgSpace.ofScheme.map sqZ.h, Bicategory.whiskerRightIso (B := SchPseudofunctor.{0})
      (eqToIso (schemeStackMap_def sqZ.h).symm) A.toSource ≪≫ sqZ.c₁.symm⟩
  let fj := ((sliceChartFunctor hW Zj).obj Oj).hom
  let tj : (sectionPairPresheaf A'.toSource Zj hW hU₂).obj (Opposite.op Oj) :=
    ⟨EtaleSiteHom.φ fj, (EtaleSiteHom.iso fj).symm⟩
  let uD := eqToIso (Sheaf.moduleDirectImage_comp_underlying
    (SchemeEtaleZariski.etaleZariskiRingedToposMorphism A'.U))
  ∀ (Y : DifferentialStackModules F) (α : Y ⟶ CW)
      (γ : F₂.obj Y ⟶ M₂) (_hγ : γ ≫ q₁ = F₂.map α)
      (t : Y.val.obj (Opposite.op Zj)) (lift : Γ(A'.i.ker.sheaf, ⊤))
      (a σ : Γ(sqZ.h.ker.sheaf, ⊤))
      (_ha : sqZ.h.ker.sheafι.app ⊤ a = A.i.app ⊤ (A'.i.ker.sheafι.app ⊤ lift))
      (s : (cotangentKernelInSourceRing.{1} (inducedEtaleRingedToposMorphism w hM hW).structureMap).val.obj (Opposite.op Zj))
      (_hw : dmConormalKernelInclusion w hM hW Zj s =
         dmConormalPulledBackFunction w hM hW (dmSectionPairPoint w hM hW pj)
           (dmChartFunction Tj (sqZ.h.ker.sheafι.app ⊤ σ)))
      (_hl : α.val.app (Opposite.op Zj) t = dmConormalClass w hM hW Zj s)
      (_hev : γ.val.app (Opposite.op Oj) (etaleSectionPullbackPub A'.toSource hW hU₂ Y Zj Oj tj t) =
        (uD.hom.app M₂).hom.app (Opposite.op (AsSmall.equiv.functor.obj ⊤))
          (model₂.hom.app (Opposite.op ⊤) (ULift.up (A'.i.pullbackSections A'.i.ker.sheaf ⊤ lift)))),
      sqZ.h.pullbackSections sqZ.h.ker.sheaf ⊤ a = sqZ.h.pullbackSections sqZ.h.ker.sheaf ⊤ σ) ∧
  let δ₁ := (RelativeDmCotangentDescent hM hU₁ hS hP₁.isAlgebraicStack p (schemeStackMap A.i)
    A.toSource A.toTarget A.overTarget.symm P I₁).val ≫ conormalTruncationMap cl₁
  let δ₂ := (RelativeDmCotangentDescent hW hU₂ hS hP₂.isAlgebraicStack q (schemeStackMap A'.i)
    A'.toSource A'.toTarget A'.overTarget.symm E I₂).val ≫ conormalTruncationMap cl₂
  let θW := yc ≪≫ dmCotangentIdentitySquareIso hW hS q Bc E
  let LG := dmStackDerivedPullback (schemeStackMap sqZ.h) hU₁ hU₂
  let a₂ := (ι.app X₀).inv ≫ G₂.map ηW.hom ≫ (dmDerivedPullbackCompIso w A'.toSource hM hW hU₂).inv.app (P.cotangentObject hM hS) ≫
    (dmEtaleDerivedTwoMorphism hM hU₂ sqZ.c₁).hom.app (P.cotangentObject hM hS) ≫
    (dmDerivedPullbackCompIso A.toSource (schemeStackMap sqZ.h) hM hU₁ hU₂).hom.app (P.cotangentObject hM hS) ≫ LG.map δ₁ ≫
    derivedSingleCochainComparison H LG (Sheaf.ringedToposPullbackCochainComparison.{1} _ _ G) (-1) M₁ ≫
    (singleFunctorIsoCompQ _ (-1)).hom.app (H.obj M₁)
  let Q₂ : CochainComplex (DifferentialStackModules (schemeStack A'.U)) ℤ ⥤ DerivedCategory (DifferentialStackModules (schemeStack A'.U)) := DerivedCategory.Q
  let e₂ := ι.app (mappingCone d₀) ≪≫ Q₂.mapIso (mappingCone.mapHomologicalComplexIso d₀ F₂)
  let j₂ := singleMapHomologicalComplex F₂ (ComplexShape.up ℤ) (-1)
  let z₂ := G₂.mapIso ((singleFunctorIsoCompQ (DifferentialStackModules F) (-1)).app CW) ≪≫
    ι.app ((CochainComplex.singleFunctor _ (-1)).obj CW) ≪≫ Q₂.mapIso (j₂.app CW)
  let b₂ := (ι.app Y₀).inv ≫ G₂.map θW.hom ≫ δ₂ ≫ (singleFunctorIsoCompQ _ (-1)).hom.app M₂
  ∀ (w' : S₂.map i ≫ S₂.map q₁ = 0), ∃ c₂, CoherentConeMap (R₂.map d₀) (S₂.map i) a₂ b₂ c₂ ∧
    c₂ ≫ Q₂.map (mappingCone.descShortComplex (ShortComplex.mk (S₂.map i) (S₂.map q₁) w')) =
      e₂.inv ≫ G₂.map (πc ≫ bc) ≫ z₂.hom := by
  intro Ic πc model α SS bc ec ibc hec₀ hbc₀ A Z t ht iZ hiZ hc ov A' sqZ hZ hrZ cartCell outer
    hU₁ hP₁ hU₂ trivialChart opensSite opens eps uD hP₂ trivialChart₂ opensSite₂ opens₂ eps₂ uD₂ G H
    M₁ model₁ I₁ cl₁ M₂ model₂ I₂ cl₂ he₁ he₂ CW η₂ F₂ G₂ R₂ S₂ ι hι
  refine (EmbeddingChartMorphism.exists_chartSquareConormalMap (X := X) (S := S) (X' := F) (S' := S) (W := A) (W' := A') hM hW sqZ M₁ model₁ I₁ cl₁
    M₂ model₂ I₂ cl₂ he₁ he₂).elim fun i zz => zz.elim fun ai zz => zz.elim fun hti hwi => ?_
  have hj : AlgebraicGeometry.IsClosedImmersion sqZ.h := by rw [hZ]; exact hiZ
  let Ij : RelativeDmCotangentPresentation (schemeStackMap sqZ.h) :=
    RelativeDmCotangentPresentation.ofSmoothAtlas hU₂ hU₁.isAlgebraicStack
      hU₁.isAlgebraicStack.nonempty_smoothAtlas.some
  let Nj := comparisonIdeal sqZ.h
  refine (exists_chartConormalEnd_of_isClosedImmersion sqZ.h Ij Nj (Iso.refl _)).elim fun rj zz =>
    zz.elim fun _ zz => zz.elim fun clj zz => zz.elim fun _ hej => ?_
  refine (coneSpecialization_conormalChart hW hM w Ic sqZ.h A'.toSource A.toSource sqZ.c₁
    Ij Nj rj bc ec clj hec₀ hbc₀ hej).elim fun rT zz => zz.elim fun kj zz => zz.elim fun mj zz =>
    zz.elim fun cj zz => zz.elim fun cb zz => zz.elim fun hEj zz => zz.elim fun hkj zz =>
    zz.elim fun hmj zz => zz.elim fun hpj zz => zz.elim fun hcb hμ => ?_
  let μ := F₂.map (eqToHom (dmConormalModule_def w hM hW)) ≫ cb ≫ cj.hom
  have hisoμ : IsIso μ := coneSpecialization_muIso hW hM w Ic sqZ.h A'.toSource A.toSource
    sqZ.c₁ Ij A'.etale A.etale cartCell bc clj ibc μ hμ
  have commj : sqZ.h ≫ A.i = 𝟙 A'.U ≫ A'.i := by rw [Category.id_comp,hZ]
  have := A'.isClosedImmersion
  refine (coneSpecialization_projectionMate (j := A'.i) (j' := sqZ.h) (f := 𝟙 A'.U) (r := A.i)
    commj M₂ model₂ I₂ cl₂ Nj rj Ij clj he₂ hej).elim fun bj zz =>
    zz.elim fun aj zz => zz.elim fun hbj hsec => ?_
  have hfId : schemeStackMap (𝟙 A'.U) = 𝟙 (schemeStack A'.U).toSchPseudofunctor := Stack.schemeStackMap_id_eq
  have hrId : schemeStackMap sqZ.r = 𝟙 (schemeStack A.P).toSchPseudofunctor := by
    rw [hrZ]; exact Stack.schemeStackMap_id_eq
  let ej : sm(sqZ.h) ≫ sm(A.i) ≅ sm(A'.i) :=
    ai ≪≫ whiskerLeftIso (B := SchPseudofunctor.{0}) (schemeStackMap A'.i) (eqToIso hrId) ≪≫ ρ_ _
  let topT := ((schemeEtaleComparisonFunctor A'.U).obj (Scheme.Etale.mk (𝟙 A'.U))).object
  let Oj := (zariskiRestrictionSiteFunctor (schemeStack A'.U).toSchPseudofunctor A'.U topT.v topT.isEtale).obj ⊤
  refine (coneSpecialization_chooseProjection (U := schemeStack A'.U) (M := schemeStack A.U) (S := A.P)
    (p := schemeStackMap A.i) (j := schemeStackMap A'.i) hU₂ hU₁ hP₂.isAlgebraicStack (schemeStackMap sqZ.h)
    (Stack.schemeStackMap_isClosedImmersion sqZ.h) I₁ I₂ Ij cl₁ cl₂ clj hrId hfId ai aj i bj μ hti hbj Oj ej).elim
    fun dj zz => zz.elim fun vj zz => zz.elim fun hvj zz => zz.elim fun q₁ zz =>
    zz.elim fun hproj zz => zz.elim fun wq zz => zz.elim fun ex zz =>
    zz.elim fun hi zz => zz.elim fun b zz => zz.elim fun hb hq => ?_
  refine ⟨i,q₁,wq,ex,hwi,?_,?_⟩
  · exact coneSpecialization_matchLocal hW hM sqZ Nj rj rT kj mj cj cb hEj hkj hmj hpj hcb A.i M₂ model₂ bj dj vj hvj q₁ hproj (hsec ⊤)
  intro δ₁ δ₂ θW LG a₂ Q₂ e₂ j₂ z₂ b₂ w'
  have hk : IsRepresentableWith (fun _ _ _ => True) A.toTarget :=
    ⟨A.smooth.1, A.smooth.2.1, fun T t => ⟨(A.smooth.2.2 T t).choose, trivial⟩⟩
  obtain ⟨eh,ho,C,D,PJ,K₁,L₁,l',x',z',hl',π',hr',c,hc',hπ⟩ :=
    coneSpecialization_chartModel hS hw mc cartc hBase hmc hec sqZ.h
      (schemeStackMap A.i) (schemeStackMap A'.i) A.toTarget hk A.toSource A'.toSource
      (schemeStackMap sqZ.h) rfl sqZ.c₁ A.overTarget.symm ej hM hW hU₁ hU₂ hP₁.isAlgebraicStack
      (Stack.schemeStackMap_isClosedImmersion sqZ.h) A'.etale ι hι d₀ ηW yc πc model
  have hcell : eh = A'.overTarget.symm := by
    apply Iso.ext
    ext T x
    have hh := ho T.as x
    have hh' := outer (ej ≪≫ (ρ_ _).symm) T.as x
    rw [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl] at hh
    have key := (cancel_epi _).mp (hh.trans hh'.symm)
    simp only [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom] at key
    exact key
  subst eh
  have hle : (Q.obj K₁).IsLE (-1) := coneSpecialization_chartLE hU₁ hU₂ hP₁.isAlgebraicStack (schemeStackMap sqZ.h) I₁ C cl₁ x'
  exact @coneSpecialization_chartProjection X F S hM hW hS p q w P Bc E Ic X₀ Y₀ d₀ ηW yc πc CW bc (schemeStack A'.U) (schemeStack A.U) A.P (schemeStackMap A.i) (schemeStackMap A'.i) hU₂ hU₁ hP₁.isAlgebraicStack
    (schemeStackMap sqZ.h) I₁ I₂ Ij C D PJ A.toSource A'.toSource A.toTarget A.overTarget.symm A'.overTarget.symm
    sqZ.c₁ M₁ M₂ Nj cl₁ cl₂ clj ej i b q₁ μ hisoμ hi hb hq K₁ L₁ l' hle x' z' π' hl' hr' ι hι hμ ⟨c,hc',hπ⟩ w'
end HodgeAtoms
