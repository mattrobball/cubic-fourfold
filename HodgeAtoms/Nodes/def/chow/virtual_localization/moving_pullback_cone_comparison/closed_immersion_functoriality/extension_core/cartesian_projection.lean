module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex.assembly
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_map
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.descended_change
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.closed_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.closed_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.chart_cochain
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.ringed_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmCotangentPresentationIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.Vanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_descent_counit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_descent_unit_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_le
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_qcoh
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh
public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.descent_change_presentation
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.closed_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.immersion_descended
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.cotangent_cone_model
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.closed_cech
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.reflect_epi_homology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_module_pullback_conservative.relativeDmCotangentModulePullback_faithful
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.composite_base.api
public noncomputable section
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open CategoryTheory.Pretriangulated
open CategoryTheory Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open CategoryTheory.Sheaf
attribute [local instance] _root_.Child1
open CochainComplex DerivedCategory
attribute [local instance] cechSiteHasDerivedCategory
/-- The normalized cone model on the represented Čech nerves of a Cartesian map of presentations. -/
def RelativeDmCotangentPresentationMap.ConeModel {U M S : StackInGroupoids.{0}}
    {p : M.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {q : U.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (hU : IsDeligneMumford U) (hP : IsDeligneMumford M) (hS : IsAlgebraicStack S)
    (i : U.toSchPseudofunctor ⟶ M.toSchPseudofunctor)
    (hi : HodgeAtoms.Stack.IsClosedImmersion i)
    (e : i ≫ p ≅ q)
    (P : RelativeDmCotangentPresentation p)
    [locP : HasDerivedCategory.{1} (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing M.toSchPseudofunctor)))]
    [locU : HasDerivedCategory.{1} (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing U.toSchPseudofunctor)))]
    (B : RelativeDmCotangentPresentation q)
    (Pmap : RelativeDmCotangentPresentationMap P B i (𝟙 _) (e ≪≫ (ρ_ q).symm))
    (hcart : IsTwoCartesian (A := schemeStack B.source.U) (B := U) (C := schemeStack P.source.U)
      (D := M) B.source.map (schemeStackMap Pmap.sourceMap) i P.source.map)
    {X Y : CochainComplex (SheafOfModules.{1}
        (ringCatSheaf (structureSheafCommRing U.toSchPseudofunctor))) ℤ}
    (l : X ⟶ Y) (x : Q.obj X ≅ (dmStackDerivedPullback i hP hU).obj (P.cotangentObject hP hS))
    (y : Q.obj Y ≅ B.cotangentObject hU hS) :
    let cov := etaleCover_of_closedCartesian i hi P.source.map B.source.map (schemeStackMap Pmap.sourceMap) Pmap.sourceComm hcart
    let I : RelativeDmCotangentPresentation i := ⟨P.source, B.source, Pmap.sourceMap, Pmap.sourceComm, cov⟩
    (Q.obj (mappingCone l) ⟶ I.cotangentObject hU hP.isAlgebraicStack) → Prop := by
  intro cov I π
  let idS : S.toSchPseudofunctor ⟶ S.toSchPseudofunctor := 𝟙 _
  let sU := U.toSchPseudofunctor
  let sP := M.toSchPseudofunctor
  let sS := S.toSchPseudofunctor
  let idU : sU ⟶ sU := 𝟙 _
  let idP : sP ⟶ sP := 𝟙 _
  let hIdU := stackIdentity_isRepresentable U
  let hIdP := stackIdentity_isRepresentable M
  let hIdS := stackIdentity_isRepresentable S
  let cellI := (Bicategory.rightUnitor (a := sU) (b := sP) i).trans
    (Bicategory.leftUnitor (a := sU) (b := sP) i).symm
  let cellP := (Bicategory.rightUnitor (a := sP) (b := sS) p).trans
    (Bicategory.leftUnitor (a := sP) (b := sS) p).symm
  let pCech := relativeCechSquareSourceMap hP.isAlgebraicStack hU.isAlgebraicStack
    idP idU hIdP hIdU i i cellI
    P.source B.source Pmap.sourceMap Pmap.sourceComm
  let dP := relativeCechSquareSourceMap hS hP.isAlgebraicStack idS idP hIdS hIdP
    p p cellP P.base P.source P.chartMap P.chartComm
  let fp := SimplicialSpaceEtaleSite.ringedToposMorphism pCech
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism pCech)
  let fdP := SimplicialSpaceEtaleSite.ringedToposMorphism dP
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism dP)
  let εP := relativeCotangentAugmentation hP.isAlgebraicStack idP hIdP P.source hP
  let εB := relativeCotangentAugmentation hU.isAlgebraicStack idU hIdU B.source hU
  let ηi := inducedEtaleRingedToposMorphism i hP hU
  let Hsq := Pmap.totalSquares hP hU hS hS
  let cmp : Sheaf.RingedToposMorphism.Iso (εP.comp fp) (ηi.comp εB) :=
    Hsq.2.choose_spec.choose_spec.choose
  let locPC := cechSiteHasDerivedCategory (representedSmoothCech M hP.isAlgebraicStack P.source)
  let locBC := cechSiteHasDerivedCategory (representedSmoothCech U hU.isAlgebraicStack B.source)

  let cellS := (Bicategory.rightUnitor (a := sS) (b := sS) idS).trans (Bicategory.leftUnitor (a := sS) (b := sS) idS).symm
  let cellB := (Bicategory.rightUnitor (a := sU) (b := sS) q).trans
    (Bicategory.leftUnitor (a := sU) (b := sS) q).symm
  let qCech := relativeCechSquareSourceMap hS hS idS idS hIdS hIdS
    idS idS cellS P.base B.base Pmap.baseMap Pmap.baseComm
  let dB := relativeCechSquareSourceMap hS hU.isAlgebraicStack idS idU hIdS hIdU
    q q cellB B.base B.source B.chartMap B.chartComm
  let fq := SimplicialSpaceEtaleSite.ringedToposMorphism qCech
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism qCech)
  let fdB := SimplicialSpaceEtaleSite.ringedToposMorphism dB
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism dB)
  let δ : Sheaf.RingedToposMorphism.Iso (fdP.comp fp) (fq.comp fdB) := Hsq.1.choose_spec.choose
  exact CotangentConeModel εP εB ηi fp fq fdP fdB cmp δ l x y π

seal relativeCechDiagram relativeCechAlgebraicSpaceModels relativeCechIndexedDiagram in
set_option cleanup.letToHave false in
/-- A Cartesian atlas over a closed immersion realizes the composition cone by the normalized total-site model. -/
theorem coneSpecialization_cartesianProjection {U M S : StackInGroupoids.{0}}
    {p : M.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {q : U.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (hU : IsDeligneMumford U) (hP : IsDeligneMumford M) (hS : IsAlgebraicStack S)
    (i : U.toSchPseudofunctor ⟶ M.toSchPseudofunctor)
    (hi : HodgeAtoms.Stack.IsClosedImmersion i)
    (e : i ≫ p ≅ q)
    (P : RelativeDmCotangentPresentation p)
    [locP : HasDerivedCategory.{1} (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing M.toSchPseudofunctor)))]
    [locU : HasDerivedCategory.{1} (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing U.toSchPseudofunctor)))]
    (B : RelativeDmCotangentPresentation q)
    (Pmap : RelativeDmCotangentPresentationMap P B i (𝟙 _) (e ≪≫ (ρ_ q).symm))
    (hcart : IsTwoCartesian (A := schemeStack B.source.U) (B := U) (C := schemeStack P.source.U)
      (D := M) B.source.map (schemeStackMap Pmap.sourceMap) i P.source.map)
      (hBase : B.base = P.base)
    (hb : Pmap.baseMap = eqToHom (congrArg SmoothAtlas.U hBase))
    (he :
    let u₀ : HodgeAtoms.Stack.ofPresheafHom (yoneda.map (𝟙 P.base.U)) ≅ 𝟙 _ :=
      eqToIso (congrArg (fun s => HodgeAtoms.Stack.ofPresheafHom s)
        (yoneda.map_id P.base.U)) ≪≫ Pseudofunctor.ofPresheafMapId (yoneda.obj P.base.U)
    let ep := Bicategory.whiskerRightIso u₀ P.base.map ≪≫ (Bicategory.leftUnitor (a := (schemeStack P.base.U).toSchPseudofunctor) (b := S.toSchPseudofunctor) P.base.map) ≪≫ (Bicategory.rightUnitor (a := (schemeStack P.base.U).toSchPseudofunctor) (b := S.toSchPseudofunctor) P.base.map).symm
    HEq Pmap.baseComm ep)
    {X Y : CochainComplex (SheafOfModules.{1}
        (ringCatSheaf (structureSheafCommRing U.toSchPseudofunctor))) ℤ}
    (l : X ⟶ Y) (x : Q.obj X ≅ (dmStackDerivedPullback i hP hU).obj (P.cotangentObject hP hS))
    (y : Q.obj Y ≅ B.cotangentObject hU hS) :
      Q.map l ≫ y.hom = x.hom ≫ (RelativeDmCotangentDescent hP hU hS hS p q i (𝟙 _)
        (e ≪≫ (ρ_ q).symm) P B).val →
    let cov := etaleCover_of_closedCartesian i hi P.source.map B.source.map (schemeStackMap Pmap.sourceMap) Pmap.sourceComm hcart
    let I : RelativeDmCotangentPresentation i := ⟨P.source, B.source, Pmap.sourceMap, Pmap.sourceComm, cov⟩
      ∃ π : Q.obj (mappingCone l) ⟶ I.cotangentObject hU hP.isAlgebraicStack,
        RelativeDmCotangentPresentationMap.ConeModel hU hP hS i hi e P B Pmap hcart l x y π ∧
        Epi ((homologyFunctor _ (-1)).map π) ∧
        Q.map (mappingCone.inr l) ≫ π = y.hom ≫
          (dmDerivedPullbackIdentityIso U hU).inv.app (B.cotangentObject hU hS) ≫
          (RelativeDmCotangentDescent hU hU hS hP.isAlgebraicStack q i (𝟙 _) p
            ((λ_ q) ≪≫ e.symm) B I).val := by
  let sqCell := e ≪≫ (ρ_ q).symm
  let idS : S.toSchPseudofunctor ⟶ S.toSchPseudofunctor := 𝟙 _
  let cov := etaleCover_of_closedCartesian i hi P.source.map B.source.map (schemeStackMap Pmap.sourceMap) Pmap.sourceComm hcart
  let I : RelativeDmCotangentPresentation i := ⟨P.source, B.source, Pmap.sourceMap, Pmap.sourceComm, cov⟩
  let D := dmStackDerivedPullback i hP hU
  let LP := P.cotangentObject hP hS
  intro hl
  let sU := U.toSchPseudofunctor
  let sP := M.toSchPseudofunctor
  let sS := S.toSchPseudofunctor
  let idU : sU ⟶ sU := 𝟙 _
  let idP : sP ⟶ sP := 𝟙 _
  let hIdU := stackIdentity_isRepresentable U
  let hIdP := stackIdentity_isRepresentable M
  let hIdS := stackIdentity_isRepresentable S
  let cellI := (Bicategory.rightUnitor (a := sU) (b := sP) i).trans
    (Bicategory.leftUnitor (a := sU) (b := sP) i).symm
  let cellP := (Bicategory.rightUnitor (a := sP) (b := sS) p).trans
    (Bicategory.leftUnitor (a := sP) (b := sS) p).symm
  let pCech := relativeCechSquareSourceMap hP.isAlgebraicStack hU.isAlgebraicStack
    idP idU hIdP hIdU i i cellI
    P.source B.source Pmap.sourceMap Pmap.sourceComm
  let dP := relativeCechSquareSourceMap hS hP.isAlgebraicStack idS idP hIdS hIdP
    p p cellP P.base P.source P.chartMap P.chartComm
  let fp := SimplicialSpaceEtaleSite.ringedToposMorphism pCech
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism pCech)
  let fdP := SimplicialSpaceEtaleSite.ringedToposMorphism dP
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism dP)
  let εP := relativeCotangentAugmentation hP.isAlgebraicStack idP hIdP P.source hP
  let εB := relativeCotangentAugmentation hU.isAlgebraicStack idU hIdU B.source hU
  let ηi := inducedEtaleRingedToposMorphism i hP hU
  let Hsq := Pmap.totalSquares hP hU hS hS
  let cmp : Sheaf.RingedToposMorphism.Iso (εP.comp fp) (ηi.comp εB) :=
    Hsq.2.choose_spec.choose_spec.choose
  let locPC := cechSiteHasDerivedCategory (representedSmoothCech M hP.isAlgebraicStack P.source)
  let locBC := cechSiteHasDerivedCategory (representedSmoothCech U hU.isAlgebraicStack B.source)

  let cellS := (Bicategory.rightUnitor (a := sS) (b := sS) idS).trans (Bicategory.leftUnitor (a := sS) (b := sS) idS).symm
  let cellB := (Bicategory.rightUnitor (a := sU) (b := sS) q).trans
    (Bicategory.leftUnitor (a := sU) (b := sS) q).symm
  let qCech := relativeCechSquareSourceMap hS hS idS idS hIdS hIdS
    idS idS cellS P.base B.base Pmap.baseMap Pmap.baseComm
  let dB := relativeCechSquareSourceMap hS hU.isAlgebraicStack idS idU hIdS hIdU
    q q cellB B.base B.source B.chartMap B.chartComm
  let fq := SimplicialSpaceEtaleSite.ringedToposMorphism qCech
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism qCech)
  let fdB := SimplicialSpaceEtaleSite.ringedToposMorphism dB
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism dB)
  let δ : Sheaf.RingedToposMorphism.Iso (fdP.comp fp) (fq.comp fdB) := Hsq.1.choose_spec.choose
  have h₁ := (relativeDmCotangent_pasting hP hU hU hS hS hS i (𝟙 _) (𝟙 _) (𝟙 _)
    sqCell ((λ_ q) ≪≫ (ρ_ q).symm) P B B).2.2 Pmap
  have h₂ := chartImmersion_descended (f := p) (f' := q) hP hU hS P i e B Pmap hBase hb cov he
  have hp := relativeDmCotangentDescent_counit_isIso P hP hS
  have hq := isIso_structureMap_identityAtlas hS hIdS P.base B.base hBase Pmap.baseMap hb Pmap.baseComm he
  have hn := relativeDmCotangentDescent_counit_isIso B hU hS
  have hw := relativeDmCotangentDescent_counit_isIso I hU hP.isAlgebraicStack
  have hm := squareBaseRingMap_isIso fdP fdB fq fp δ hq
  have hs := isLocallySurjective_stackClosedBaseChange i hi hU.isAlgebraicStack hP.isAlgebraicStack
    B.source P.source Pmap.sourceMap Pmap.sourceComm hcart
  have hflat := relativeCotangentAugmentation_flat hU.isAlgebraicStack
    (𝟙 U.toSchPseudofunctor) (stackIdentity_isRepresentable U) B.source hU
  dsimp only at hflat
  let α := (sheafCompose _ (forget₂ CommRingCat RingCat.{1})).map εB.structureMap ≫
    (Functor.sheafPushforwardContinuousId RingCat.{1} _).inv.app
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf (representedSmoothCech U hU.isAlgebraicStack B.source)))
  let : (PresheafOfModules.pushforward.{1} (F := 𝟭 _) α.hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 _) α.hom)
  let : (SheafOfModules.pushforward.{1} (F := 𝟭 _) (J := _) (K := _) α).IsRightAdjoint :=
    (SheafOfModules.PullbackConstruction.adjunction.{1}
      (F := 𝟭 _) (J := _) (K := _) α).isRightAdjoint
  have hex := (Sheaf.modulePullback_preserves_flat (structureSheafCommRing U.toSchPseudofunctor) (SimplicialSpaceEtaleSite.structureSheaf (representedSmoothCech U hU.isAlgebraicStack B.source)) εB).2 hflat
  rw [h₁, Pmap.cotangentMap_def] at hl
  dsimp only at h₂
  let z := h₂.choose
  have hz₀ := h₂.choose_spec.1
  have hmz := h₂.choose_spec.2.1
  have heq := h₂.choose_spec.2.2
  have hlim : PreservesFiniteLimits (modulePullback.{1} (structureSheafCommRing U.toSchPseudofunctor) (SimplicialSpaceEtaleSite.structureSheaf (representedSmoothCech U hU.isAlgebraicStack B.source)) εB) := hex.1
  have hcol : PreservesFiniteColimits (modulePullback.{1} (structureSheafCommRing U.toSchPseudofunctor) (SimplicialSpaceEtaleSite.structureSheaf (representedSmoothCech U hU.isAlgebraicStack B.source)) εB) := hex.2
  let xx : Q.obj X ≅ (ringedToposTotalLeftPullback.{1} _ _ ηi).obj
      ((unboundedTotalDirectImage εP).obj (ringedToposCotangentComplex.{1} fdP)) := x
  let yy : Q.obj Y ≅ (unboundedTotalDirectImage.{1} εB).obj (ringedToposCotangentComplex.{1} fdB) := y
  change Q.map l ≫ yy.hom = xx.hom ≫ ringedToposCotangentDescendedMap εP εB ηi fp fq fdP fdB cmp δ at hl
  dsimp only [I, RelativeDmCotangentPresentation.cotangentObject, relativeCotangentDescentObject.ofRingedTopos, representedSmoothCech] at ⊢
  with_reducible_and_instances
    have site := CotangentConeModel.exists_of_surjective εP εB ηi fp fq fdP fdB cmp δ z hz₀
        hs hmz hlim hcol
    have step := site hp hn hw hm X Y l xx yy hl
    let π := step.choose
    have hc := step.choose_spec.1
    have hepi := step.choose_spec.2.1
    have hr := step.choose_spec.2.2
    refine ⟨π,?_,relativeCotangentAugmentation_reflectsEpiHomology hU B.source (-1) π hepi,?_⟩
  · exact hc
  · have eq := eq_of_heq heq
    erw [eq]
    exact hr
end HodgeAtoms.Stack
