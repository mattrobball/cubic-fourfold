module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite



public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.projection_flat.api
import all HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_canonical
import all HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_on_cech_public.smoothRelativeCotangentOnCech
import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_on_cech_public.smoothAtlasSplitPair.api
public noncomputable section
open CategoryTheory CategoryTheory.Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
namespace HodgeAtoms.Stack

universe u
set_option backward.isDefEq.respectTransparency true
attribute [local instance] smallEtaleHasDerivedCategory cechSiteHasDerivedCategory _root_.Child1
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

variable {X B S : StackInGroupoids.{u}}
  {g : StackInGroupoids.Hom X B} {h : StackInGroupoids.Hom B S}
  (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B) (hS : IsAlgebraicStack S)
  (pG : RelativeDmCotangentPresentation g)
  (pF : RelativeDmCotangentPresentation (g.vcomp h))
  (P : RelativeDmCotangentPresentationMap (X := X) (S := S) (X' := X) (S' := B)
    pF pG (𝟙 X.toSchPseudofunctor) h
    (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (g.vcomp h)))


theorem cechCorrectionAtAtlas
    (h : StackInGroupoids.Hom B S) (hB : IsAlgebraicStack B) (hS : IsAlgebraicStack S)
    (aS : SmoothAtlas S.toSchPseudofunctor) (aB : SmoothAtlas B.toSchPseudofunctor)
    (j : aB.U ⟶ aS.U) (c : ofPresheafHom (yoneda.map j) ≫ aS.map ≅ aB.map ≫ h)
    (hlift : IsSmoothAtlasLift h aS aB j c)
    {Y : SemiSimplexCategoryᵒᵖ ⥤ Spaces.AlgSpace.{u}}
    (k : Y ⟶ representedSmoothCech B hB aB)
    {C : Type (u+1)} [SmallCategory C] {J : GrothendieckTopology C}
    {R : Sheaf J CommRingCat.{u+1}}
    (ε : RingedToposMorphism R (SimplicialSpaceEtaleSite.structureSheaf Y))
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf R))]
    (hz :
    let D := smoothAtlasSplitPair h hB hS aS aB j c
    Limits.IsZero ((unboundedTotalDirectImage ε).obj ((DerivedCategory.singleFunctor _ 0).obj
      ((modulePullback _ _ (Ringed k)).obj ((modulePullback _ _ (Ringed D.d)).obj
        (sheafDifferentialPair (Ringed D.p₁).structureMap).1))))) :
    IsIso ((ringedToposTotalLeftPullback _ _ (Ringed k) ⋙ unboundedTotalDirectImage ε).map
      (DerivedCategory.Q.map (smoothRelativeCotangentOnCech.toCotangent h hB hS aS aB j c))) := by
  let D := smoothAtlasSplitPair h hB hS aS aB j c
  exact cechCorrectionSingle_of_flat (smoothAtlasCechMap h hB hS aS aB j c)
    D.p₁ D.p₂ D.d D.hd₁ D.hd₂ D.ht k
    (smoothAtlasSplitPair_p1_smooth h hB hS aS aB j c hlift) ε hz

theorem smoothProjection_of_vanishing
    (hlift : IsSmoothAtlasLift h pF.base pG.base P.baseMap P.baseComm)
    (hz :
    let D := smoothAtlasSplitPair h hB hS pF.base pG.base P.baseMap P.baseComm
    let k := presentationCechMap hX hB pG
    let ε := relativeCotangentAugmentation hX.isAlgebraicStack
      (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) pG.source hX
    Limits.IsZero ((unboundedTotalDirectImage ε).obj ((DerivedCategory.singleFunctor _ 0).obj
      ((modulePullback _ _ (Ringed k)).obj ((modulePullback _ _ (Ringed D.d)).obj
        (sheafDifferentialPair (Ringed D.p₁).structureMap).1))))) :
    IsIso (smoothPullbackToCotangentPullback hX hB hS pG pF P hlift) := by
  exact cechCorrectionAtAtlas h hB hS pF.base pG.base P.baseMap P.baseComm hlift
    (presentationCechMap hX hB pG)
    (relativeCotangentAugmentation hX.isAlgebraicStack
      (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) pG.source hX) hz

end HodgeAtoms.Stack
