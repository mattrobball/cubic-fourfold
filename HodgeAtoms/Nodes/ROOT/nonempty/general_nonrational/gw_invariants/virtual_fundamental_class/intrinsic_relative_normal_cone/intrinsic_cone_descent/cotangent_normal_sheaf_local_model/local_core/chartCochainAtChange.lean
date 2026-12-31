module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model_public.NormalSheafChartChange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartPresentationSquare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartCochainAt.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.intrinsicConormal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.cechSchemeSquare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.presentationConormalChange
public noncomputable section
namespace HodgeAtoms.Stack.CotangentLocal
open CategoryTheory AlgebraicGeometry Bicategory TauCeti.AlgebraicGeometry CategoryTheory.Sheaf
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
attribute [local instance] CategoryTheory.uliftCategory
set_option quotPrecheck false in
local notation "Et" a:arg => structureSheafCommRing (schemeStack a).toSchPseudofunctor
set_option quotPrecheck false in
local notation "Mod" a:arg => SheafOfModules.{1} (ringCatSheaf (Et a))
attribute [local irreducible] modulePullback ringedToposTotalLeftPullback ringedToposDerivedPullbackSquareIso
attribute [local irreducible] ringedInverseImage relativeCechDiagram relativeCechAlgebraicSpaceModels strictifyRepresentedDiagram SimplicialSpaceEtaleSite.pullbackFunctor relativeCotangentAugmentation inducedEtaleRingedToposMorphism SimplicialSpaceEtaleSite.ringedToposMorphism SimplicialSpaceEtaleSite.structureSheaf
set_option cleanup.letToHave false in
/-- A change of charts with a Cartesian immersion lift preserves the
intrinsic conormal map if it preserves the closed and smooth projections. -/
theorem chartCochainAt_change {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    (mc : ∀ {V W Y : Scheme.{0}} (f : V ⟶ W) (g : W ⟶ Y),
      (show (schemeStack V).toSchPseudofunctor ⟶ (schemeStack Y).toSchPseudofunctor
        from schemeStackMap (f ≫ g)) ≅ schemeStackMap f ≫ schemeStackMap g)
    (u v : RelativeConeEmbeddingChart p) (kc : NormalSheafChartChange p mc v u)
    (A : RelativeDmCotangentPresentation u.toTarget)
    (B : RelativeDmCotangentPresentation (u.toSource.vcomp p))
    (C : RelativeDmCotangentPresentation v.toTarget)
    (D : RelativeDmCotangentPresentation (v.toSource.vcomp p))
    (hS : IsAlgebraicStack S)
    (hX : IsDeligneMumford (schemeStack u.P)) (hY : IsDeligneMumford (schemeStack v.P))
    (hU : IsDeligneMumford (schemeStack u.U)) (hV : IsDeligneMumford (schemeStack v.U))
    (U : RelativeDmCotangentPresentation (u.toSource.vcomp p))
    (V : RelativeDmCotangentPresentation (v.toSource.vcomp p))
    (T : RelativeDmCotangentPresentation (schemeStackMap u.i))
    (T' : RelativeDmCotangentPresentation (schemeStackMap v.i))
    [locX : HasDerivedCategory.{1} (Mod u.P)] [locY : HasDerivedCategory.{1} (Mod v.P)]
    [locU : HasDerivedCategory.{1} (Mod u.U)] [locV : HasDerivedCategory.{1} (Mod v.U)]
    {K M : Mod u.U} {K' M' : Mod v.U}
    (d : K ⟶ M) (d' : K' ⟶ M') :
    let b := 𝟙 S.toSchPseudofunctor
    let m {Y Z : Scheme.{0}} (f : Y ⟶ Z) :
        (schemeStack Y).toSchPseudofunctor ⟶ (schemeStack Z).toSchPseudofunctor := schemeStackMap f
    let a := kc.ambient
    let ei := u.overTarget ≪≫ (Bicategory.rightUnitor (a := (schemeStack u.U).toSchPseudofunctor)
      (b := S.toSchPseudofunctor) (u.toSource.vcomp p)).symm
    let ej := v.overTarget ≪≫ (Bicategory.rightUnitor (a := (schemeStack v.U).toSchPseudofunctor)
      (b := S.toSchPseudofunctor) (v.toSource.vcomp p)).symm
    let eg := a.overTarget ≪≫ (Bicategory.rightUnitor (a := (schemeStack v.P).toSchPseudofunctor)
      (b := S.toSchPseudofunctor) v.toTarget).symm
    let eh := (Bicategory.associator (B := SchPseudofunctor.{0}) (m a.chartMap) u.toSource p).symm ≪≫
      whiskerRightIso kc.sourceCell.symm p ≪≫ (Bicategory.rightUnitor (a := (schemeStack v.U).toSchPseudofunctor)
      (b := S.toSchPseudofunctor) (v.toSource.vcomp p)).symm
    let ηI := inducedEtaleRingedToposMorphism (m u.i) hX hU
    let ηJ := inducedEtaleRingedToposMorphism (m v.i) hY hV
    let ηG := inducedEtaleRingedToposMorphism (m a.ambientMap) hX hY
    let ηH := inducedEtaleRingedToposMorphism (m a.chartMap) hU hV
    let r := (mc v.i a.ambientMap).symm ≪≫ eqToIso (congrArg m a.commutingSquare) ≪≫ mc a.chartMap u.i
    let top : RingedToposMorphism.Iso (ηI.comp ηH) (ηG.comp ηJ) :=
      (ringedToposIsoSymm (etaleRingedToposCompositionIso (m u.i) (m a.chartMap) hX hU hV)).trans
        ((etaleRingedToposTwoCellIso hX hV r.symm).trans
          (etaleRingedToposCompositionIso (m a.ambientMap) (m v.i) hX hY hV))
    let W := modulePullback (Et u.U) (Et v.U) ηH
    letI : W.Additive := (modulePullback_preserves_kflat_and_quasi_iso _ _ ηH).choose
    let P := ringedToposTotalLeftPullback (Et u.U) (Et v.U) ηH
    let L := A.cotangentObject hX hS
    let L' := C.cotangentObject hY hS
    ∀ (I : RelativeDmCotangentPresentationMap A B (m u.i) b ei)
      (J : RelativeDmCotangentPresentationMap C D (m v.i) b ej)
      (G : RelativeDmCotangentPresentationMap A C (m a.ambientMap) b eg),
    IsIso I.baseMap →
    IsTwoCartesian B.source.map (m I.sourceMap) (m u.i) A.source.map →
    ∀ (k : Arrow.mk (W.map d) ⟶ Arrow.mk d')
      (sm : (dmStackDerivedPullback (m u.i) hX hU).obj L ≅ (DerivedCategory.singleFunctor _ 0).obj M)
      (sm' : (dmStackDerivedPullback (m v.i) hY hV).obj L' ≅ (DerivedCategory.singleFunctor _ 0).obj M')
      (closed : (DerivedCategory.TStructure.t.truncGE (-1)).obj (T.cotangentObject hU hX.isAlgebraicStack) ≅
        ((DerivedCategory.singleFunctor _ 0).obj K)⟦(1 : ℤ)⟧)
      (closed' : (DerivedCategory.TStructure.t.truncGE (-1)).obj (T'.cotangentObject hV hY.isAlgebraicStack) ≅
        ((DerivedCategory.singleFunctor _ 0).obj K')⟦(1 : ℤ)⟧)
      (χ : U.cotangentObject hU hS ⟶ DerivedCategory.Q.obj ((cochainDoubleFunctor _ (-1)).obj (Arrow.mk d)))
      (χ' : V.cotangentObject hV hS ⟶ DerivedCategory.Q.obj ((cochainDoubleFunctor _ (-1)).obj (Arrow.mk d'))),
    chartCochainAt hS u hU hX A U T d sm closed χ B I →
    chartCochainAt hS v hV hY C V T' d' sm' closed' χ' D J →
    let cl := (DerivedCategory.TStructure.t.truncGE (-1)).mapIso (schemeCotangentPresentationIso u.i T) ≪≫ closed
    let cl' := (DerivedCategory.TStructure.t.truncGE (-1)).mapIso (schemeCotangentPresentationIso v.i T') ≪≫ closed'
    let π := (DerivedCategory.TStructure.t.truncGEπ (-1)).app _ ≫ cl.hom ≫
      ((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by simp)).hom.app K
    let π' := (DerivedCategory.TStructure.t.truncGEπ (-1)).app _ ≫ cl'.hom ≫
      ((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by simp)).hom.app K'
    P.map π ≫ ringedToposSinglePullbackComparison ηH (-1) K ≫
      (DerivedCategory.singleFunctor _ (-1)).map k.left = ringedToposCotangentBaseChange ηI ηJ ηG ηH top ≫ π' →
    P.map sm.hom ≫ ringedToposSinglePullbackComparison ηH 0 M ≫
      (DerivedCategory.singleFunctor _ 0).map k.right =
      (ringedToposDerivedPullbackSquareIso ηI ηJ ηG ηH top).inv.app L ≫
        (dmStackDerivedPullback (m v.i) hY hV).map (G.cotangentMap hX hY hS hS) ≫ sm'.hom →
    P.map χ ≫ (ringedToposPullbackCochainComparison (Et u.U) (Et v.U) ηH).app
        ((cochainDoubleFunctor _ (-1)).obj (Arrow.mk d)) ≫
      DerivedCategory.Q.map ((cochainDoubleFunctorMapComplexIso W (-1)).inv.app
        (Arrow.mk d) ≫ (cochainDoubleFunctor _ (-1)).map k) =
      (RelativeDmCotangentDescent hU hV hS hS (u.toSource.vcomp p) (v.toSource.vcomp p)
        (m a.chartMap) b eh U V).val ≫ χ' := by
  intro b m a ei ej eg eh ηI ηJ ηG ηH r top W P L L' I J G hI hc k sm sm' closed closed' χ χ' cu cv
  refine fun hcl hsm => ?_
  refine (chartChangePresentationSquare mc u v kc A B C D I J G hI hc).elim fun H hH => ?_
  have wp := cechSchemeSquare hX.isAlgebraicStack hU.isAlgebraicStack hY.isAlgebraicStack hV.isAlgebraicStack
    A.source B.source C.source D.source u.i v.i a.ambientMap a.chartMap
    I.sourceMap J.sourceMap G.sourceMap H.sourceMap I.sourceComm J.sourceComm G.sourceComm H.sourceComm
    a.commutingSquare.symm hH.1
  have thin : ∀ T, Quiver.IsThin ((schemeStack u.P).toSchPseudofunctor.obj T) :=
    fun T (x y : ULift.{1} (Discrete ((yoneda.obj u.P).obj T.as))) => inferInstanceAs (Subsingleton (x ⟶ y))
  refine ((chartCochainAt_iff hS u hU hX A U T d sm closed χ B I).mp cu).2.2.2.elim fun c hc' => ?_
  refine ((chartCochainAt_iff hS v hV hY C V T' d' sm' closed' χ' D J).mp cv).2.2.2.elim fun c' hd' => ?_
  refine intrinsicConormalSquare hU hV hS hS (m a.chartMap) b eh U B V D H _ χ χ' c c' hc'.2 hd'.2 ?_
  exact presentationConormalChange (m u.i) (m v.i) (m a.ambientMap) (m a.chartMap) eh I J G H
    hX hU hY hV hS r.symm thin hH.1 d d' (hH.2.2 hS) wp k sm sm' _ _ c c' hc'.1 hd'.1 hcl hsm
end HodgeAtoms.Stack.CotangentLocal
