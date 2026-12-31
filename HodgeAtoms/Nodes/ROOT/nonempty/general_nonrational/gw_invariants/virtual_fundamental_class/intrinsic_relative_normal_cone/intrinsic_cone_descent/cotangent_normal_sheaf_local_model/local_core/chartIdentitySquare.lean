module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model_public.NormalSheafChartChange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartPresentationSquare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartCochainAt.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.intrinsicConormal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.cechThinSquare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.presentationConormalChange
import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso_self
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
set_option backward.isDefEq.respectTransparency false in
/-- For a fixed chart and immersion presentation, a change of ambient
presentation preserving the two end projections induces the same conormal map. -/
theorem chartCochainAt_identitySquare {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    (u : RelativeConeEmbeddingChart p)
    (A : RelativeDmCotangentPresentation u.toTarget)
    (B : RelativeDmCotangentPresentation (u.toSource.vcomp p))
    (C : RelativeDmCotangentPresentation u.toTarget)
    (D : RelativeDmCotangentPresentation (u.toSource.vcomp p))
    (hS : IsAlgebraicStack S)
    (hX : IsDeligneMumford (schemeStack u.P)) (hU : IsDeligneMumford (schemeStack u.U))
    (U : RelativeDmCotangentPresentation (u.toSource.vcomp p))
    (T : RelativeDmCotangentPresentation (schemeStackMap u.i))
    [locX : HasDerivedCategory.{1} (Mod u.P)] [locU : HasDerivedCategory.{1} (Mod u.U)]
    {K M : Mod u.U} (d : K ⟶ M) :
    let b := 𝟙 S.toSchPseudofunctor
    let m {Y Z : Scheme.{0}} (f : Y ⟶ Z) :
        (schemeStack Y).toSchPseudofunctor ⟶ (schemeStack Z).toSchPseudofunctor := schemeStackMap f
    let ei := u.overTarget ≪≫ (Bicategory.rightUnitor (a := (schemeStack u.U).toSchPseudofunctor)
      (b := S.toSchPseudofunctor) (u.toSource.vcomp p)).symm
    let g := 𝟙 (schemeStack u.P).toSchPseudofunctor
    let h := 𝟙 (schemeStack u.U).toSchPseudofunctor
    let eg : g ≫ u.toTarget ≅ u.toTarget ≫ b := (λ_ _) ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) u.toTarget).symm
    let _eh : h ≫ u.toSource.vcomp p ≅ u.toSource.vcomp p ≫ b := (λ_ _) ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (u.toSource.vcomp p)).symm
    let ηI := inducedEtaleRingedToposMorphism (m u.i) hX hU
    let ηG := inducedEtaleRingedToposMorphism g hX hX
    let ηH := inducedEtaleRingedToposMorphism h hU hU
    let e : h ≫ m u.i ≅ m u.i ≫ g := (λ_ _) ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (m u.i)).symm
    let top : RingedToposMorphism.Iso (ηI.comp ηH) (ηG.comp ηI) :=
      (ringedToposIsoSymm (etaleRingedToposCompositionIso (m u.i) h hX hU hU)).trans
        ((etaleRingedToposTwoCellIso hX hU e).trans
          (etaleRingedToposCompositionIso g (m u.i) hX hX hU))
    let W := modulePullback (Et u.U) (Et u.U) ηH
    letI : W.Additive := (modulePullback_preserves_kflat_and_quasi_iso _ _ ηH).choose
    let P := ringedToposTotalLeftPullback (Et u.U) (Et u.U) ηH
    let L := A.cotangentObject hX hS
    let L' := C.cotangentObject hX hS
    ∀ (I : RelativeDmCotangentPresentationMap A B (m u.i) b ei)
      (J : RelativeDmCotangentPresentationMap C D (m u.i) b ei)
      (G : RelativeDmCotangentPresentationMap A C g b eg),
    IsIso I.baseMap →
    IsTwoCartesian B.source.map (m I.sourceMap) (m u.i) A.source.map →
    ∀ (k : Arrow.mk (W.map d) ⟶ Arrow.mk d)
      (sm : (dmStackDerivedPullback (m u.i) hX hU).obj L ≅ (DerivedCategory.singleFunctor _ 0).obj M)
      (sm' : (dmStackDerivedPullback (m u.i) hX hU).obj L' ≅ (DerivedCategory.singleFunctor _ 0).obj M)
      (closed : (DerivedCategory.TStructure.t.truncGE (-1)).obj (T.cotangentObject hU hX.isAlgebraicStack) ≅
        ((DerivedCategory.singleFunctor _ 0).obj K)⟦(1 : ℤ)⟧)
      (χ : U.cotangentObject hU hS ⟶ DerivedCategory.Q.obj ((cochainDoubleFunctor _ (-1)).obj (Arrow.mk d)))
      (χ' : U.cotangentObject hU hS ⟶ DerivedCategory.Q.obj ((cochainDoubleFunctor _ (-1)).obj (Arrow.mk d))),
    chartCochainAt hS u hU hX A U T d sm closed χ B I →
    chartCochainAt hS u hU hX C U T d sm' closed χ' D J →
    let cl := (DerivedCategory.TStructure.t.truncGE (-1)).mapIso (schemeCotangentPresentationIso u.i T) ≪≫ closed
    let π := (DerivedCategory.TStructure.t.truncGEπ (-1)).app _ ≫ cl.hom ≫
      ((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by simp)).hom.app K
    P.map π ≫ ringedToposSinglePullbackComparison ηH (-1) K ≫
      (DerivedCategory.singleFunctor _ (-1)).map k.left = ringedToposCotangentBaseChange ηI ηI ηG ηH top ≫ π →
    P.map sm.hom ≫ ringedToposSinglePullbackComparison ηH 0 M ≫
      (DerivedCategory.singleFunctor _ 0).map k.right =
      (ringedToposDerivedPullbackSquareIso ηI ηI ηG ηH top).inv.app L ≫
        (dmStackDerivedPullback (m u.i) hX hU).map (G.cotangentMap hX hX hS hS) ≫ sm'.hom →
    (ringedToposPullbackCochainComparison (Et u.U) (Et u.U) ηH).app
        ((cochainDoubleFunctor _ (-1)).obj (Arrow.mk d)) ≫
      DerivedCategory.Q.map ((cochainDoubleFunctorMapComplexIso W (-1)).inv.app
        (Arrow.mk d) ≫ (cochainDoubleFunctor _ (-1)).map k) =
      (dmDerivedPullbackIdentityIso (schemeStack u.U) hU).hom.app _ →
    χ = χ' := by
  intro b m ei g h eg eh ηI ηG ηH e top W P L L' I J G hI hc k sm sm' closed χ χ' cu cv
  refine fun hcl hsm hk => ?_
  have lift := cartesianPresentationSquare u.i u.i g h eh I J G e (by
    intro Z t
    let x := ((Pseudofunctor.StrongTrans.isoApp ei ⟨Z⟩).hom.toNatTrans.app t)
    suffices x ≫ (𝟙 _ ≫ 𝟙 _) = (u.toTarget.app ⟨Z⟩).toFunctor.map (𝟙 _ ≫ 𝟙 _) ≫
      (𝟙 _ ≫ 𝟙 _) ≫ x by
      simp only [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
      simp only [x, Pseudofunctor.StrongTrans.isoApp_hom] at this
      exact this
    simp) hc
  refine lift.elim fun H hH => ?_
  have wp := cechThinSquare hX.isAlgebraicStack hU.isAlgebraicStack hX.isAlgebraicStack hU.isAlgebraicStack
    A.source B.source C.source D.source u.i u.i g h
    I.sourceMap J.sourceMap G.sourceMap H.sourceMap I.sourceComm J.sourceComm G.sourceComm H.sourceComm
    e hH.1
  have thin : ∀ T, Quiver.IsThin ((schemeStack u.P).toSchPseudofunctor.obj T) :=
    fun T (x y : ULift.{1} (Discrete ((yoneda.obj u.P).obj T.as))) => inferInstanceAs (Subsingleton (x ⟶ y))
  refine ((chartCochainAt_iff hS u hU hX A U T d sm closed χ B I).mp cu).2.2.2.elim fun c hc' => ?_
  refine ((chartCochainAt_iff hS u hU hX C U T d sm' closed χ' D J).mp cv).2.2.2.elim fun c' hd' => ?_
  let z := dmDerivedPullbackIdentityIso (schemeStack u.U) hU
  have sq := presentationConormalChange (m u.i) (m u.i) g h eh I J G H
    hX hU hX hU hS e thin hH.1 d d (hH.2.2 hS) wp k sm sm' _ _ c c' hc'.1 hd'.1 hcl hsm
  rw [hk] at sq
  have hj := intrinsicConormalSquare hU hU hS hS h b eh U B U D H (z.hom.app _) χ χ' c c' hc'.2 hd'.2 sq
  have hi : z.inv.app (U.cotangentObject hU hS) ≫
      (RelativeDmCotangentDescent hU hU hS hS (u.toSource.vcomp p) (u.toSource.vcomp p)
        h b eh U U).val = 𝟙 _ := dmCotangentIdentitySquareIso_self hU hS _ U
  have hh := congrArg (fun f => z.inv.app (U.cotangentObject hU hS) ≫ f) hj
  erw [z.hom.naturality χ, Iso.inv_hom_id_app_assoc, ← Category.assoc, hi, Category.id_comp] at hh
  exact hh
end HodgeAtoms.Stack.CotangentLocal
