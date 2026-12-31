module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex.assembly
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_map
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.tower_descent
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
public noncomputable section
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Bicategory
open CategoryTheory.Pretriangulated
open CategoryTheory Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open CategoryTheory.Sheaf
attribute [local instance] _root_.Child1
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
theorem closedCotangentTriangle_of_cartesian {U M S : StackInGroupoids.{0}}
    {p : M.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {q : U.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (hU : IsDeligneMumford U) (hP : IsDeligneMumford M) (hS : IsAlgebraicStack S)
    (i : U.toSchPseudofunctor ⟶ M.toSchPseudofunctor)
    (hi : HodgeAtoms.Stack.IsClosedImmersion i)
    (sqCell : i ≫ p ≅ q ≫ 𝟙 S.toSchPseudofunctor)
    (P : RelativeDmCotangentPresentation p)
    (I : RelativeDmCotangentPresentation i)
    [locP : HasDerivedCategory.{1} (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing M.toSchPseudofunctor)))]
    [locU : HasDerivedCategory.{1} (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing U.toSchPseudofunctor)))] :
    let D := dmStackDerivedPullback i hP hU
    let LP := @RelativeDmCotangentPresentation.cotangentObject _ _ _ hP hS P locP
    let LI := @RelativeDmCotangentPresentation.cotangentObject _ _ _ hU hP.isAlgebraicStack I locU
  let idS : S.toSchPseudofunctor ⟶ S.toSchPseudofunctor := 𝟙 _
  ∀ (B : RelativeDmCotangentPresentation q)
      (hBase : B.base = P.base)
      (Pmap : RelativeDmCotangentPresentationMap P B i idS sqCell),
    Pmap.baseMap = eqToHom (congrArg SmoothAtlas.U hBase) →
    let u₀ : HodgeAtoms.Stack.ofPresheafHom (yoneda.map (𝟙 P.base.U)) ≅ 𝟙 _ :=
      eqToIso (congrArg (fun s => HodgeAtoms.Stack.ofPresheafHom s)
        (yoneda.map_id P.base.U)) ≪≫ Pseudofunctor.ofPresheafMapId (yoneda.obj P.base.U)
    let ep := Bicategory.whiskerRightIso u₀ P.base.map ≪≫ (Bicategory.leftUnitor (a := (schemeStack P.base.U).toSchPseudofunctor) (b := S.toSchPseudofunctor) P.base.map) ≪≫ (Bicategory.rightUnitor (a := (schemeStack P.base.U).toSchPseudofunctor) (b := S.toSchPseudofunctor) P.base.map).symm
    HEq Pmap.baseComm ep →
    IsTwoCartesian (A := schemeStack B.source.U) (B := U) (C := schemeStack P.source.U) (D := M) B.source.map (schemeStackMap Pmap.sourceMap) i P.source.map →
    ∃ (β : B.cotangentObject hU hS ⟶ LI) (δ : LI ⟶ (D.obj LP)⟦(1 : ℤ)⟧),
      Triangle.mk (Pmap.cotangentMap hP hU hS hS) β δ ∈ distTriang _ := by
  intro D LP LI idS B hBase Pmap hb u₀ ep he hcart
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
  let L := ringedToposTotalLeftPullback _ _ εB
  let adj := (derivedPullbackDirectImageAdjunction.{1} _ _ εB).derivedAdj
  have hp := relativeDmCotangentDescent_counit_isIso P hP hS
  have hbc := Pmap.isIso_chartClosedBaseChange hP hU hS hS
    (etaleCover_of_closedCartesian i hi P.source.map B.source.map
      (schemeStackMap Pmap.sourceMap) Pmap.sourceComm hcart)
  have hq := isIso_structureMap_identityAtlas hS hIdS P.base B.base hBase Pmap.baseMap hb Pmap.baseComm he
  have hle : (D.obj LP).IsLE 0 := (ringedToposTotalLeftPullback_structures _ _ ηi).2.1
    0 LP (relativeDmCotangent_isLE P hP hS)
  have hua : IsIso (adj.unit.app (D.obj LP)) :=
    relativeDmCotangentUnitIso B hU hS (D.obj LP) 0 hle
      (stacksTag08F4DerivedPullbackQcoh i hP hU LP
        (relativeDmCotangent_cohomology_isQuasicoherent P hP hS)) adj
  have hui : IsIso (adj.unit.app LI) :=
    relativeDmCotangentUnitIso B hU hS LI 0 (relativeDmCotangent_isLE I hU hP.isAlgebraicStack)
      (relativeDmCotangent_cohomology_isQuasicoherent I hU hP.isAlgebraicStack) adj
  let bc := ringedToposCotangentBaseChange.{1} ηi fp εP εB (ringedToposIsoSymm cmp)
  let k₀ : L.obj LI ≅ ringedToposCotangentComplex.{1} fp := L.mapIso (dmCotangentPresentationIso hU hP i I).symm ≪≫ @asIso _ _ _ _ bc hbc
  rw [Pmap.cotangentMap_def]
  dsimp only [D, LP, RelativeDmCotangentPresentation.cotangentObject,
    relativeCotangentDescentObject.ofRingedTopos, dmStackDerivedPullback] at hua
  let cshift := unboundedTotalDirectImage_commShift_isTriangulated εB
  let cs := cshift.choose
  have ht : (unboundedTotalDirectImage εB).IsTriangulated := cshift.choose_spec
  set_option backward.isDefEq.respectTransparency true in
    with_reducible_and_instances
      have step := chartTowerDescendedTriangle dP pCech dB qCech εP εB ηi cmp δ LI k₀ hq hp hua hui
      dsimp only [D, LP, RelativeDmCotangentPresentation.cotangentObject,
        relativeCotangentDescentObject.ofRingedTopos, dmStackDerivedPullback, representedSmoothCech] at step ⊢
      exact step

end HodgeAtoms.Stack
