module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.section_models.pullback_naturality.mate
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartNormalizedSquare
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartNormalizedSquare
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_conormal_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartFlatWitness.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_conormal_comparison.refinement.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartSliceArrowMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartOverOrdinary
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartOverSchemeOfModels
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_pulled_module_compat.section_order_chart_slice_comparison_normalized
import Mathlib.Combinatorics.Quiver.ReflQuiver
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory
namespace HodgeAtoms.Stack.CotangentLocal

/- The composition cell of represented stacks, written as in the normal-sheaf local model. -/
set_option quotPrecheck false in
local notation "mapComp" =>
  (fun {V W Y : Scheme.{0}} (f : V ⟶ W) (g : W ⟶ Y) =>
    (eqToIso (congrArg (HodgeAtoms.Stack.ofPresheafHom) (CategoryTheory.yoneda.map_comp f g)) ≪≫
      CategoryTheory.Pseudofunctor.ofPresheafMapComp (CategoryTheory.yoneda.map f) (CategoryTheory.yoneda.map g) :
      (show (schemeStack V).toSchPseudofunctor ⟶ (schemeStack Y).toSchPseudofunctor
        from HodgeAtoms.schemeStackMap (f ≫ g)) ≅
        HodgeAtoms.schemeStackMap f ≫ HodgeAtoms.schemeStackMap g))

set_option allowUnsafeReducibility true in
attribute [local reducible] CategoryTheory.Functor.mapArrow StackOver.ofSlice CategoryTheory.Arrow.mk schemeStack AlgSpace.ofScheme CategoryTheory.ObjectProperty.lift CategoryTheory.ObjectProperty.ι CategoryTheory.inducedFunctor
attribute [local instance 1100] CategoryTheory.Limits.hasFiniteLimits_of_hasCountableLimits

attribute [local irreducible] Sheaf.modulePullback inducedEtaleRingedToposMorphism schemeEtaleZariskiModulePresheaf
attribute [local irreducible] Sheaf.moduleDirectImage normalChartSliceModules
set_option allowUnsafeReducibility true in
attribute [local irreducible] chartSchemeConormalMap
attribute [local instance 1200] CategoryTheory.instHasWeakSheafifyOfHasSheafify
open CategoryTheory.Sheaf
attribute [local irreducible] ringedToposTotalLeftPullback ringedToposDerivedPullbackSquareIso
attribute [local irreducible] ringedInverseImage relativeCechDiagram relativeCechAlgebraicSpaceModels strictifyRepresentedDiagram SimplicialSpaceEtaleSite.pullbackFunctor relativeCotangentAugmentation SimplicialSpaceEtaleSite.ringedToposMorphism SimplicialSpaceEtaleSite.structureSheaf
set_option allowUnsafeReducibility true in
attribute [local reducible] CategoryTheory.sheafCompose CategoryTheory.Functor.sheafPushforwardContinuous
  CategoryTheory.Functor.whiskeringRight CategoryTheory.Functor.whiskeringLeft CategoryTheory.Functor.comp
-- Keep restriction and localization folded when comparing the two composites.
set_option allowUnsafeReducibility true in
attribute [local irreducible] SheafOfModules.overMap Functor.mapDerivedCategory
  derivedTwoTermRestrictionIso derivedSliceModuleRestrictionComp
  cochainDoubleFunctor DerivedCategory.Q
-- Compare the modules, maps and sections separately before applying the adjunction.
public theorem chartMateSection_reindex {X Y : Scheme.{0}} (f : Y ⟶ X) (W : X.Opens) :
    let RX := ringCatSheaf (structureSheafCommRing (schemeStack X).toSchPseudofunctor)
    let RY := ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)
    let etaMap := inducedEtaleRingedToposMorphism (schemeStackMap f)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y))
    let adj := modulePullbackDirectImageAdjunction.{1} _ _ etaMap
    ∀ {M M' : SheafOfModules.{1} RX} {N N' : SheafOfModules.{1} RY}
      {k : (modulePullback _ _ etaMap).obj M ⟶ N} {k' : (modulePullback _ _ etaMap).obj M' ⟶ N'}
      {x : (schemeEtaleZariskiModulePresheaf X M).obj (op W)}
      {x' : (schemeEtaleZariskiModulePresheaf X M').obj (op W)}
      {y : (schemeEtaleZariskiModulePresheaf Y N).obj (op (f ⁻¹ᵁ W))}
      {y' : (schemeEtaleZariskiModulePresheaf Y N').obj (op (f ⁻¹ᵁ W))},
    y = chartMateSection f (adj.homEquiv M N k) W x →
    M = M' → N = N' → HEq k k' → HEq x x' → HEq y y' →
    y' = chartMateSection f (adj.homEquiv M' N' k') W x' := by
  intro RX RY etaMap adj M M' N N' k k' x x' y y' h hm hn hk hx hy
  subst M' N'
  cases (eq_of_heq hk)
  cases (eq_of_heq hx)
  cases (eq_of_heq hy)
  exact h

set_option cleanup.letToHave false in
/-- The normalized conormal comparisons commute on the two étale slices. -/
public theorem chartSliceConormal_normalized {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ T, IsGroupoid (F.obj ⟨T⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite _ F (fun T => hF (op T)))
    [locEt : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf
      (structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)))]
    (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    {S : StackInGroupoids.{0}} (hS : IsAlgebraicStack S)
    (p : StackInGroupoids.Hom (StackOver.ofSlice F hF hStk).X S)
    (A : RelativeDmCotangentPresentation p) (a : SmoothAtlas S.toSchPseudofunctor)
    (u v : RelativeConeEmbeddingChart p)
    (kc : NormalSheafChartChange p mapComp v u)
    : IsNormalizedChartConormalSquare F hF hStk site hDM hS p A a u v kc := by
  intro b L sameu Oqu Flqu toFlatu conormalu RUu EtUu loc₁ datu
    samev Oqv Flqv toFlatv conormalv RUv EtUv loc₂ datv hbf
    hPu hU RPu locPu presentationu U omegaModelu Ωu hgu Hu du hdu rawMapu
    hPv hV RPv locPv presentationv V omegaModelv Ωv hgv Hv dv hdv rawMapv
    dG hG iu iv hnat resF s sM sG d₁ d₂ E₁ e₁ e₂ e₃ L₁ mmu rawu
    E₂ e₄ e₅ e₆ L₂ mmv rawv P H β hβl hβr
  let _ : ∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩) := fun T => hF (op T)
  have hbm := chartSliceArrow_map F hF hStk u v kc.ambient.chartMap kc.sourceCell b
  let locAu : HasDerivedCategory.{1} EtUu :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso EtUu (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard EtUu))
  let locAv : HasDerivedCategory.{1} EtUv :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso EtUv (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard EtUv))
  let g : EtaleSiteHom (normalSheafChartEtaleObject v).object (normalSheafChartEtaleObject u).object :=
    ⟨AlgSpace.ofScheme.map kc.ambient.chartMap, kc.sourceCell⟩
  have hp := @schemeStackMap_representableEtale v.U u.U kc.ambient.chartMap kc.ambient.chartEtale
  refine (IntegralSubstack.sectionOrderChartSliceComparison_normalized hU (schemeStackMap kc.ambient.chartMap) hp).elim fun j₀ hj₀ => ?_
  refine (chartOver_ordinary hDM g hp j₀ hj₀).elim fun ec hh => hh.elim fun ac hca => ?_
  let α : normalChartSliceModules hDM (normalSheafChartEtaleObject u).object ⋙
      Sheaf.modulePullback.{1}
        (structureSheafCommRing (ofAlgSpace (normalSheafChartEtaleObject u).object.V).toSchPseudofunctor)
        (structureSheafCommRing (ofAlgSpace (normalSheafChartEtaleObject v).object.V).toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism (Pseudofunctor.ofPresheafMap g.φ.hom)
          (algebraicSpace_isDeligneMumford (normalSheafChartEtaleObject u).object.V)
          (algebraicSpace_isDeligneMumford (normalSheafChartEtaleObject v).object.V)) ≅
      SheafOfModules.overMap (ringCatSheaf (structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)) g ⋙
        normalChartSliceModules hDM (normalSheafChartEtaleObject v).object := Functor.isoWhiskerLeft (normalChartSliceModules hDM (normalSheafChartEtaleObject u).object) j₀ ≪≫ ac
  have ho := hca.2.2

  let Iu := RelativeDmCotangentPresentation.ofSmoothAtlas (f := schemeStackMap u.i)
    hU hPu.isAlgebraicStack hPu.isAlgebraicStack.nonempty_smoothAtlas.some
  with_reducible_and_instances
    refine @chartFlatComparison_refine Base F hF hStk site hDM S p u hS a A locEt hU U _
      du hdu datu sameu
      hgu du rfl HEq.rfl locAu (Arrow.mk d₁)
      (by
        refine congrArg (fun J : Flqu ⥤ EtUu => Arrow.mk (J.map (toFlatu.map du))) ?_
        rfl) mmu ?_ _
      (fun modelMu modelGu fixedMu fixedGu limu colimu addu bu bdu
        smu clu hcu mu hsu hmu squ => ?_)
  · unfold rawMapu at rawu
    unfold normalChartFlatConormalComparison at rawu ⊢
    with_reducible_and_instances exact rawu
  let Iv := RelativeDmCotangentPresentation.ofSmoothAtlas (f := schemeStackMap v.i)
    hV hPv.isAlgebraicStack hPv.isAlgebraicStack.nonempty_smoothAtlas.some
  with_reducible_and_instances
    refine @chartFlatComparison_refine Base F hF hStk site hDM S p v hS a A locEt hV V _
      dv hdv datv samev
      hgv dv rfl HEq.rfl locAv (Arrow.mk d₂)
      (by
        refine congrArg (fun J : Flqv ⥤ EtUv => Arrow.mk (J.map (toFlatv.map dv))) ?_
        rfl) mmv ?_ _
      (fun modelMv modelGv fixedMv fixedGv limv colimv addv bv bdv
        smv clv hcv mv hsv hmv sqv => ?_)
  · unfold rawMapv at rawv
    unfold normalChartFlatConormalComparison at rawv ⊢
    with_reducible_and_instances exact rawv
  have heql := heq_of_eq hβl
  have heqr := heq_of_eq hβr
  let kl := chartOverComponent α (Arrow.mk d₁).left (N := (Arrow.mk d₂).left) β.left
  let kr := chartOverComponent α (Arrow.mk d₁).right (N := (Arrow.mk d₂).right) β.right
  let ΦD := Sheaf.moduleDirectImage.{1} datu.vA
  let ΨD := Sheaf.moduleDirectImage.{1} datv.vA
  have mates := @chartFlatComparison_mates_over Base F hF hStk site hDM S p u v
    (bigFlatToSmallEtaleRingedTopos F hF hStk site hDM)
    (bigFlatToSmallEtaleRingedTopos_spec F hF hStk site hDM).choose
    kc.ambient.chartMap kc.sourceCell hp sameu samev _ hbm.symm hbf _ _ iu iv datu datv hnat
    j₀ hj₀ ec ac hca.2.1
    kc.ambient.ambientMap kc.ambient.commutingSquare Hu Hv
    dG ΦD ΨD rfl rfl
    _ _ _ _ β.left β.right rfl rfl rfl rfl
    modelMu modelMv modelGu modelGv fixedMu fixedMv fixedGu fixedGv
    _ _ sM sG H HEq.rfl heql heqr kl kr rfl rfl
  let Ou := ringCatSheaf (structureSheafCommRing (schemeStack u.U).toSchPseudofunctor)
  let := derivedSheafLocallySmall Ou
  let locu : HasDerivedCategory.{1} (SheafOfModules.{1} Ou) :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso (SheafOfModules.{1} Ou) (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard (SheafOfModules.{1} Ou)))

  let Ov := ringCatSheaf (structureSheafCommRing (schemeStack v.U).toSchPseudofunctor)
  let := derivedSheafLocallySmall Ov
  let locv : HasDerivedCategory.{1} (SheafOfModules.{1} Ov) :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso (SheafOfModules.{1} Ov) (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard (SheafOfModules.{1} Ov)))
  let O := ringCatSheaf (structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)
  let Z : AlgebraicSpaceEtaleObject (schemeStack u.U).toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj v.U, schemeStackMap kc.ambient.chartMap, hp⟩
  let := normalChartSliceModules_isEquivalence_general hU Z
  let := (sliceModuleRestriction_exact Ou Z).1.1
  let := (sliceModuleRestriction_exact Ou Z).1.2
  have limD := @preservesFiniteLimits_of_natIso _ _ _ _ _ _ j₀.symm
    (@comp_preservesFiniteLimits _ _ _ _ _ _ (SheafOfModules.overFunctor.{1} Ou Z)
      (normalChartSliceModules hU Z) (sliceModuleRestriction_exact Ou Z).1.1
      (PreservesLimits.preservesFiniteLimits (normalChartSliceModules hU Z)))
  have colimD := @preservesFiniteColimits_of_natIso _ _ _ _ _ _ j₀.symm
    (@comp_preservesFiniteColimits _ _ _ _ _ _ (SheafOfModules.overFunctor.{1} Ou Z)
      (normalChartSliceModules hU Z) (sliceModuleRestriction_exact Ou Z).1.2
      (PreservesColimits.preservesFiniteColimits (normalChartSliceModules hU Z)))
  let eu := sliceModuleRestriction_exact O (normalSheafChartEtaleObject u).object
  let ev := sliceModuleRestriction_exact O (normalSheafChartEtaleObject v).object
  exact @chartOver_schemeOfModels _ S p hDM hS A u v _ (by rfl) kc U a V α ho
    locEt locu locv locAu locAv
    eu.1.1 eu.1.2 ⟨by intros; rfl⟩ ev.1.1 ev.1.2 ⟨by intros; rfl⟩
    limu colimu addu limv colimv addv (eu.2 g).1 (eu.2 g).2 ⟨by intros; with_unfolding_all rfl⟩
    limD colimD
    bu bv bdu bdv _ _ β mmu mmv β.left β.right rfl rfl
    kc.ambient.chartMap kc.ambient.commutingSquare rfl kl kr HEq.rfl HEq.rfl
    dG hG modelGu modelGv mu mv modelMu modelMv Iu Iv smu smv clu clv
    squ.1 sqv.2 hcu hcv (by
      intro W x
      refine chartMateSection_reindex kc.ambient.chartMap W (mates.1 W x) ?_ ?_ ?_ ?_ ?_
      all_goals rfl) hsu hsv hmu hmv (by
      intro W x
      refine chartMateSection_reindex kc.ambient.chartMap W (mates.2 W x) ?_ ?_ ?_ ?_ ?_
      all_goals rfl)
end HodgeAtoms.Stack.CotangentLocal
