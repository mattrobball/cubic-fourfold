module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.closedProjection_identity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartIdentitySquare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.identityDoublePullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.smoothProjectionIdentity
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
/-- A compatible change of ambient presentation leaves the intrinsic conormal map of a fixed chart unchanged. -/
theorem chartCochainAt_identity {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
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
    let eg : g ≫ u.toTarget ≅ u.toTarget ≫ b := (λ_ _) ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) u.toTarget).symm
    let L := A.cotangentObject hX hS
    let L' := C.cotangentObject hX hS
    ∀ (I : RelativeDmCotangentPresentationMap A B (m u.i) b ei)
      (J : RelativeDmCotangentPresentationMap C D (m u.i) b ei)
      (_G : RelativeDmCotangentPresentationMap A C g b eg),
    IsIso I.baseMap →
    IsTwoCartesian B.source.map (m I.sourceMap) (m u.i) A.source.map →
    ∀ (sm : (dmStackDerivedPullback (m u.i) hX hU).obj L ≅ (DerivedCategory.singleFunctor _ 0).obj M)
      (sm' : (dmStackDerivedPullback (m u.i) hX hU).obj L' ≅ (DerivedCategory.singleFunctor _ 0).obj M)
      (closed : (DerivedCategory.TStructure.t.truncGE (-1)).obj (T.cotangentObject hU hX.isAlgebraicStack) ≅
        ((DerivedCategory.singleFunctor _ 0).obj K)⟦(1 : ℤ)⟧)
      (χ : U.cotangentObject hU hS ⟶ DerivedCategory.Q.obj ((cochainDoubleFunctor _ (-1)).obj (Arrow.mk d)))
      (χ' : U.cotangentObject hU hS ⟶ DerivedCategory.Q.obj ((cochainDoubleFunctor _ (-1)).obj (Arrow.mk d))),
    chartCochainAt hS u hU hX A U T d sm closed χ B I →
    chartCochainAt hS u hU hX C U T d sm' closed χ' D J →
    sm.hom = (dmStackDerivedPullback (m u.i) hX hU).map
      ((dmDerivedPullbackIdentityIso (schemeStack u.P) hX).inv.app L ≫
        (RelativeDmCotangentDescent hX hX hS hS u.toTarget u.toTarget g b eg A C).val) ≫ sm'.hom →
    χ = χ' := by
  intro b m ei g eg L L' I J G hI hc sm sm' closed χ χ' cu cv hs
  let w := inducedEtaleRingedToposMorphism (𝟙 (schemeStack u.U).toSchPseudofunctor) hU hU
  let R := Et u.U
  let W := modulePullback R R w
  let j := modulePullbackTwoIso.{1} (etaleRingedToposIdentityIso (schemeStack u.U) hU) ≪≫ modulePullbackIdIso R
  let k : W.mapArrow.obj (Arrow.mk d) ⟶ Arrow.mk d :=
    Arrow.homMk (j.hom.app K) (j.hom.app M) (j.hom.naturality d).symm
  have hm := (relativeDmCotangent_pasting hX hX hX hS hS hS g b g b eg eg A C C).2.2 G
  rw [hm] at hs
  refine chartCochainAt_identitySquare u A B C D hS hX hU U T d I J G hI hc k sm sm' closed χ χ' cu cv ?_
    (smoothProjection_identity hX hU (m u.i) L L' (G.cotangentMap hX hX hS hS) M sm.hom sm'.hom hs)
    (identityDoublePullback (schemeStack u.U) hU d)
  exact closedProjection_identity hU hX (m u.i) K _
end HodgeAtoms.Stack.CotangentLocal
