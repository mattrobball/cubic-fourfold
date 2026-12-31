module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.presentationPastes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.presentationBasePastes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.conormalChange.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartCochainAt
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_map.api
public noncomputable section
namespace HodgeAtoms.Stack.CotangentLocal
open AlgebraicGeometry CategoryTheory Bicategory TauCeti.AlgebraicGeometry CategoryTheory.Sheaf CategoryTheory.Sheaf.RingedToposMorphism
open SimplicialSpaceEtaleSite
open scoped Bicategory Pseudofunctor.StrongTrans
universe u
local notation "R" a:arg => ringedToposMorphism a (pullbackFunctor_isSiteMorphism a)
set_option quotPrecheck false in local notation "unitCell" f:arg =>
  (Bicategory.rightUnitor (B := SchPseudofunctor) f).trans
    (Bicategory.leftUnitor (B := SchPseudofunctor) f).symm
open TauCeti.SheafOfModules (ringCatSheaf)
attribute [local instance] _root_.Child1
set_option quotPrecheck false in
local notation "Et" a:arg => structureSheafCommRing (a).toSchPseudofunctor
set_option hygiene false in
set_option quotPrecheck false in
local notation "Mod" a:arg => SheafOfModules.{u+1} (ringCatSheaf (Et a))
attribute [local irreducible] modulePullback ringedToposTotalLeftPullback ringedToposDerivedPullbackSquareIso
attribute [local irreducible] ringedInverseImage relativeCechDiagram relativeCechAlgebraicSpaceModels strictifyRepresentedDiagram SimplicialSpaceEtaleSite.pullbackFunctor relativeCotangentAugmentation inducedEtaleRingedToposMorphism SimplicialSpaceEtaleSite.ringedToposMorphism SimplicialSpaceEtaleSite.structureSheaf
set_option cleanup.letToHave false in
/-- A square of cotangent presentations compatible with both projections
intertwines the associated conormal maps. -/
theorem presentationConormalChange
    {X U Y V : StackInGroupoids.{u}} {S : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {u₀ : U.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {y : Y.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {v : V.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f} {B : RelativeDmCotangentPresentation u₀}
    {C : RelativeDmCotangentPresentation y} {D : RelativeDmCotangentPresentation v}
    (i : U.toSchPseudofunctor ⟶ X.toSchPseudofunctor) (j : V.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor) (h : V.toSchPseudofunctor ⟶ U.toSchPseudofunctor)
    {ei : i ≫ f ≅ u₀ ≫ 𝟙 S.toSchPseudofunctor}
    {ej : j ≫ y ≅ v ≫ 𝟙 S.toSchPseudofunctor}
    {eg : g ≫ f ≅ y ≫ 𝟙 S.toSchPseudofunctor}
    (eh : h ≫ u₀ ≅ v ≫ 𝟙 S.toSchPseudofunctor)
    (I : RelativeDmCotangentPresentationMap A B i (𝟙 S.toSchPseudofunctor) ei)
    (J : RelativeDmCotangentPresentationMap C D j (𝟙 S.toSchPseudofunctor) ej)
    (G : RelativeDmCotangentPresentationMap A C g (𝟙 S.toSchPseudofunctor) eg)
    (H : RelativeDmCotangentPresentationMap B D h (𝟙 S.toSchPseudofunctor) eh)
    (hX : IsDeligneMumford X) (hU : IsDeligneMumford U)
    (hY : IsDeligneMumford Y) (hV : IsDeligneMumford V)
    (hS : IsAlgebraicStack S) (e : h ≫ i ≅ j ≫ g)
    (thin : ∀ T, Quiver.IsThin (X.toSchPseudofunctor.obj T)) (ha : H.sourceMap ≫ I.sourceMap = J.sourceMap ≫ G.sourceMap)
    [locX : HasDerivedCategory.{u+1} (Mod X)]
    [locU : HasDerivedCategory.{u+1} (Mod U)]
    [locY : HasDerivedCategory.{u+1} (Mod Y)]
    [locV : HasDerivedCategory.{u+1} (Mod V)]
    {K M : Mod U} {K' M' : Mod V}
    (d : K ⟶ M) (d' : K' ⟶ M') :
    let b := 𝟙 S.toSchPseudofunctor
    let hs := stackIdentity_isRepresentable S
    let pI := relativeCechSquareSourceMap hX.isAlgebraicStack hU.isAlgebraicStack (𝟙 X.toSchPseudofunctor) (𝟙 U.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable U) i i (unitCell i)
      A.source B.source I.sourceMap I.sourceComm
    let pJ := relativeCechSquareSourceMap hY.isAlgebraicStack hV.isAlgebraicStack (𝟙 Y.toSchPseudofunctor) (𝟙 V.toSchPseudofunctor)
      (stackIdentity_isRepresentable Y) (stackIdentity_isRepresentable V) j j (unitCell j)
      C.source D.source J.sourceMap J.sourceComm
    let pG := relativeCechSquareSourceMap hX.isAlgebraicStack hY.isAlgebraicStack (𝟙 X.toSchPseudofunctor) (𝟙 Y.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable Y) g g (unitCell g)
      A.source C.source G.sourceMap G.sourceComm
    let pH := relativeCechSquareSourceMap hU.isAlgebraicStack hV.isAlgebraicStack (𝟙 U.toSchPseudofunctor) (𝟙 V.toSchPseudofunctor)
      (stackIdentity_isRepresentable U) (stackIdentity_isRepresentable V) h h (unitCell h)
      B.source D.source H.sourceMap H.sourceComm
    let qI := relativeCechSquareSourceMap hS hS b b hs hs b b (unitCell b) A.base B.base I.baseMap I.baseComm
    let qJ := relativeCechSquareSourceMap hS hS b b hs hs b b (unitCell b) C.base D.base J.baseMap J.baseComm
    let qG := relativeCechSquareSourceMap hS hS b b hs hs b b (unitCell b) A.base C.base G.baseMap G.baseComm
    let qH := relativeCechSquareSourceMap hS hS b b hs hs b b (unitCell b) B.base D.base H.baseMap H.baseComm
    let dA := relativeCechSquareSourceMap hS hX.isAlgebraicStack b (𝟙 _) hs (stackIdentity_isRepresentable _)
      f f (unitCell f) A.base A.source A.chartMap A.chartComm
    let dB := relativeCechSquareSourceMap hS hU.isAlgebraicStack b (𝟙 _) hs (stackIdentity_isRepresentable _)
      u₀ u₀ (unitCell u₀) B.base B.source B.chartMap B.chartComm
    let dC := relativeCechSquareSourceMap hS hY.isAlgebraicStack b (𝟙 _) hs (stackIdentity_isRepresentable _)
      y y (unitCell y) C.base C.source C.chartMap C.chartComm
    let dD := relativeCechSquareSourceMap hS hV.isAlgebraicStack b (𝟙 _) hs (stackIdentity_isRepresentable _)
      v v (unitCell v) D.base D.source D.chartMap D.chartComm
    let δI : RingedToposMorphism.Iso ((R dA).comp (R pI)) ((R qI).comp (R dB)) :=
      (I.totalSquares hX hU hS hS).1.choose_spec.choose
    let δJ : RingedToposMorphism.Iso ((R dC).comp (R pJ)) ((R qJ).comp (R dD)) :=
      (J.totalSquares hY hV hS hS).1.choose_spec.choose
    let _δG : RingedToposMorphism.Iso ((R dA).comp (R pG)) ((R qG).comp (R dC)) :=
      (G.totalSquares hX hY hS hS).1.choose_spec.choose
    let _δH : RingedToposMorphism.Iso ((R dB).comp (R pH)) ((R qH).comp (R dD)) :=
      (H.totalSquares hU hV hS hS).1.choose_spec.choose
    let ηI := inducedEtaleRingedToposMorphism i hX hU
    let ηJ := inducedEtaleRingedToposMorphism j hY hV
    let ηG := inducedEtaleRingedToposMorphism g hX hY
    let ηH := inducedEtaleRingedToposMorphism h hU hV
    let εA := relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) A.source hX
    let εB := relativeCotangentAugmentation hU.isAlgebraicStack (𝟙 U.toSchPseudofunctor) (stackIdentity_isRepresentable U) B.source hU
    let εC := relativeCotangentAugmentation hY.isAlgebraicStack (𝟙 Y.toSchPseudofunctor) (stackIdentity_isRepresentable Y) C.source hY
    let εD := relativeCotangentAugmentation hV.isAlgebraicStack (𝟙 V.toSchPseudofunctor) (stackIdentity_isRepresentable V) D.source hV
    let cI : RingedToposMorphism.Iso (εA.comp (R pI)) (ηI.comp εB) := (I.totalSquares hX hU hS hS).2.choose_spec.choose_spec.choose
    let cJ : RingedToposMorphism.Iso (εC.comp (R pJ)) (ηJ.comp εD) := (J.totalSquares hY hV hS hS).2.choose_spec.choose_spec.choose
    let _cG : RingedToposMorphism.Iso (εA.comp (R pG)) (ηG.comp εC) := (G.totalSquares hX hY hS hS).2.choose_spec.choose_spec.choose
    let _cH : RingedToposMorphism.Iso (εB.comp (R pH)) (ηH.comp εD) := (H.totalSquares hU hV hS hS).2.choose_spec.choose_spec.choose
    let top : RingedToposMorphism.Iso (ηI.comp ηH) (ηG.comp ηJ) := (ringedToposIsoSymm (etaleRingedToposCompositionIso i h hX hU hV)).trans
      ((etaleRingedToposTwoCellIso (f := h ≫ i) (g := j ≫ g) hX hV e).trans (etaleRingedToposCompositionIso g j hX hY hV))
    let SA := ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
      (representedSmoothCech X hX.isAlgebraicStack A.source))
    let EA := SheafOfModules.{u+1} SA
    let lA := derivedSheafLocallySmall SA
    let aA : HasDerivedCategory.{u+1} EA :=
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso EA (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard EA))
    let SB := ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
      (representedSmoothCech U hU.isAlgebraicStack B.source))
    let EB := SheafOfModules.{u+1} SB
    let lB := derivedSheafLocallySmall SB
    let aB : HasDerivedCategory.{u+1} EB :=
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso EB (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard EB))
    let SC := ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
      (representedSmoothCech Y hY.isAlgebraicStack C.source))
    let EC := SheafOfModules.{u+1} SC
    let lC := derivedSheafLocallySmall SC
    let aC : HasDerivedCategory.{u+1} EC :=
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso EC (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard EC))
    let SD := ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
      (representedSmoothCech V hV.isAlgebraicStack D.source))
    let ED := SheafOfModules.{u+1} SD
    let lD := derivedSheafLocallySmall SD
    let aD : HasDerivedCategory.{u+1} ED :=
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso ED (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard ED))
    let W := modulePullback (Et U) (Et V) ηH
    letI : W.Additive := (modulePullback_preserves_kflat_and_quasi_iso _ _ ηH).choose
    let P := ringedToposTotalLeftPullback (Et U) (Et V) ηH
    let L := A.cotangentObject hX hS
    let L' := C.cotangentObject hY hS
    qH ≫ qI = qJ ≫ qG → pH ≫ pI = pJ ≫ pG →
    ∀ (k : W.mapArrow.obj (Arrow.mk d) ⟶ Arrow.mk d')
      (sm : (dmStackDerivedPullback i hX hU).obj L ≅ (DerivedCategory.singleFunctor _ 0).obj M)
      (sm' : (dmStackDerivedPullback j hY hV).obj L' ≅ (DerivedCategory.singleFunctor _ 0).obj M')
      (cl : (DerivedCategory.TStructure.t.truncGE (-1)).obj (ringedToposCotangentComplex.{u+1} ηI) ≅
        ((DerivedCategory.singleFunctor _ 0).obj K)⟦(1 : ℤ)⟧)
      (cl' : (DerivedCategory.TStructure.t.truncGE (-1)).obj (ringedToposCotangentComplex.{u+1} ηJ) ≅
        ((DerivedCategory.singleFunctor _ 0).obj K')⟦(1 : ℤ)⟧)
      (χ : B.cotangentObject hU hS ⟶ DerivedCategory.Q.obj ((cochainDoubleFunctor _ (-1)).obj (Arrow.mk d)))
      (χ' : D.cotangentObject hV hS ⟶ DerivedCategory.Q.obj ((cochainDoubleFunctor _ (-1)).obj (Arrow.mk d'))),
    isRingedSquareConormalModel.{u+1} (R pI) (R qI) (R dA) (R dB) εA εB ηI δI cI d sm cl χ →
    isRingedSquareConormalModel.{u+1} (R pJ) (R qJ) (R dC) (R dD) εC εD ηJ δJ cJ d' sm' cl' χ' →
    let π := (DerivedCategory.TStructure.t.truncGEπ (-1)).app _ ≫ cl.hom ≫
      ((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by simp)).hom.app K
    let π' := (DerivedCategory.TStructure.t.truncGEπ (-1)).app _ ≫ cl'.hom ≫
      ((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by simp)).hom.app K'
    P.map π ≫ ringedToposSinglePullbackComparison ηH (-1) K ≫
      (DerivedCategory.singleFunctor _ (-1)).map k.left = ringedToposCotangentBaseChange ηI ηJ ηG ηH top ≫ π' →
    P.map sm.hom ≫ ringedToposSinglePullbackComparison ηH 0 M ≫
      (DerivedCategory.singleFunctor _ 0).map k.right =
      (ringedToposDerivedPullbackSquareIso ηI ηJ ηG ηH top).inv.app L ≫
        (dmStackDerivedPullback j hY hV).map (G.cotangentMap hX hY hS hS) ≫ sm'.hom →
    P.map χ ≫ (ringedToposPullbackCochainComparison (Et U) (Et V) ηH).app
        ((cochainDoubleFunctor _ (-1)).obj (Arrow.mk d)) ≫
      DerivedCategory.Q.map ((cochainDoubleFunctorMapComplexIso W (-1)).inv.app
        (Arrow.mk d) ≫ (cochainDoubleFunctor _ (-1)).map k) =
      H.cotangentMap hU hV hS hS ≫ χ' := by
  intro b hs pI pJ pG pH qI qJ qG qH dA dB dC dD δI δJ δG δH ηI ηJ ηG ηH εA εB εC εD cI cJ cG cH top
    SA EA lA aA SB EB lB aB SC EC lC aC SD ED lD aD
  refine fun hq wp k sm sm' cl cl' χ χ' h₁ h₂ hcl hsm => ?_
  refine (presentationSquarePastes i j g h eh I J G H hX hU hY hV hS e thin ha wp).elim fun cube hc => ?_
  have hb := presentationBasePastes i j g h eh I J G H hX hU hY hV hS hq wp
  rw [RelativeDmCotangentPresentationMap.cotangentMap_def] at hsm ⊢
  exact isRingedSquareConormalModel_change cH cG hc.1 hc.2 (R dA) (R dC) (R qG) δG
    (R dB) (R dD) (R qI) (R qJ) (R qH) δI δJ δH d d' k hb sm sm' cl cl' χ χ' h₁ h₂ hcl hsm
end HodgeAtoms.Stack.CotangentLocal
