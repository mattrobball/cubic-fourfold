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
seal relativeCechDiagram relativeCechAlgebraicSpaceModels relativeCechIndexedDiagram in
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- On compatible presentations the tower triangle has the two canonical
descent arrows, with the second normalized by the identity pullback. -/
theorem closedCotangentTriangle_canonical {U M S : StackInGroupoids.{0}}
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
      (ringCatSheaf (structureSheafCommRing U.toSchPseudofunctor)))] :
    ∃ (B : RelativeDmCotangentPresentation q) (I : RelativeDmCotangentPresentation i)
      (δ : I.cotangentObject hU hP.isAlgebraicStack ⟶
        ((dmStackDerivedPullback i hP hU).obj (P.cotangentObject hP hS))⟦(1 : ℤ)⟧),
      Triangle.mk (RelativeDmCotangentDescent hP hU hS hS p q i (𝟙 _)
          (e ≪≫ (ρ_ q).symm) P B).val
        ((dmDerivedPullbackIdentityIso U hU).inv.app (B.cotangentObject hU hS) ≫
          (RelativeDmCotangentDescent hU hU hS hP.isAlgebraicStack q i (𝟙 _) p
            ((λ_ q) ≪≫ e.symm) B I).val) δ ∈ distTriang _ := by
  let sqCell := e ≪≫ (ρ_ q).symm
  obtain ⟨B, Pmap, hBase, hb, he, hcart⟩ := relativeDmCotangentClosedBaseLift P i hi sqCell
  have cov := etaleCover_of_closedCartesian i hi P.source.map B.source.map
    (schemeStackMap Pmap.sourceMap) Pmap.sourceComm hcart
  let I : RelativeDmCotangentPresentation i := ⟨P.source, B.source, Pmap.sourceMap, Pmap.sourceComm, cov⟩
  let D := dmStackDerivedPullback i hP hU
  let LP := P.cotangentObject hP hS
  have h₁ := (relativeDmCotangent_pasting hP hU hU hS hS hS i (𝟙 _) (𝟙 _) (𝟙 _)
    sqCell ((λ_ q) ≪≫ (ρ_ q).symm) P B B).2.2 Pmap
  have h₂ := chartImmersion_descended (f := p) (f' := q) hP hU hS P i e B Pmap hBase hb cov he
  refine ⟨B, I, ?_⟩
  let sU := U.toSchPseudofunctor
  let sP := M.toSchPseudofunctor
  let sS := S.toSchPseudofunctor
  let idS := 𝟙 S.toSchPseudofunctor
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
  have hq := isIso_structureMap_identityAtlas hS hIdS P.base B.base hBase Pmap.baseMap hb Pmap.baseComm he
  have hle : (D.obj LP).IsLE 0 := (ringedToposTotalLeftPullback_structures _ _ ηi).2.1
    0 LP (relativeDmCotangent_isLE P hP hS)
  have hua : IsIso (adj.unit.app (D.obj LP)) :=
    relativeDmCotangentUnitIso B hU hS (D.obj LP) 0 hle
      (stacksTag08F4DerivedPullbackQcoh i hP hU LP
        (relativeDmCotangent_cohomology_isQuasicoherent P hP hS)) adj
  rw [h₁, Pmap.cotangentMap_def]
  dsimp only [D, LP, RelativeDmCotangentPresentation.cotangentObject,
    relativeCotangentDescentObject.ofRingedTopos, dmStackDerivedPullback] at hua
  let cshift := unboundedTotalDirectImage_commShift_isTriangulated εB
  let cs := cshift.choose
  have ht : (unboundedTotalDirectImage εB).IsTriangulated := cshift.choose_spec
  set_option backward.isDefEq.respectTransparency true in
    with_reducible_and_instances
      dsimp only at h₂
      refine h₂.elim fun z hz => ?_
      refine hz.elim fun hz₀ hz => ?_
      have step := chartTowerDescendedChange dP pCech dB qCech εP εB ηi cmp δ z hz₀ hz.1 hq hp hua
      have eq := eq_of_heq hz.2
      erw [eq]
      dsimp only [D, LP, I, RelativeDmCotangentPresentation.cotangentObject,
        relativeCotangentDescentObject.ofRingedTopos, dmStackDerivedPullback, representedSmoothCech, ringedToposCotangentComplex] at step ⊢
      exact step

end HodgeAtoms.Stack
