module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.tower_unit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.ringed_descent
public noncomputable section
open CategoryTheory CategoryTheory.Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
namespace HodgeAtoms.Stack

universe u
set_option backward.isDefEq.respectTransparency false
attribute [local instance] smallEtaleHasDerivedCategory cechSiteHasDerivedCategory _root_.Child1
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

variable {U V T : SemiSimplexCategoryᵒᵖ ⥤ Spaces.AlgSpace.{u}}
  (t : U ⟶ V) (d : T ⟶ U)



open DerivedCategory CategoryTheory.Limits

theorem chartTowerDescendedTriangle
    {W : SemiSimplexCategoryᵒᵖ ⥤ Spaces.AlgSpace.{u}}
    (s : T ⟶ W) (q : W ⟶ V)
    {C C' : Type (u+1)} [SmallCategory C] [SmallCategory C']
    {J : GrothendieckTopology C} {J' : GrothendieckTopology C'}
    {R : Sheaf J CommRingCat.{u+1}} {R' : Sheaf J' CommRingCat.{u+1}}
    (ε : RingedToposMorphism R (SimplicialSpaceEtaleSite.structureSheaf U))
    (ε' : RingedToposMorphism R' (SimplicialSpaceEtaleSite.structureSheaf T))
    (η : RingedToposMorphism R R')
    (cmp : RingedToposMorphism.Iso (ε.comp (Ringed d)) (η.comp ε'))
    (e : RingedToposMorphism.Iso ((Ringed t).comp (Ringed d)) ((Ringed q).comp (Ringed s)))
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf R))]
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf R'))]
    [(unboundedTotalDirectImage ε').CommShift ℤ]
    [(unboundedTotalDirectImage ε').IsTriangulated]
    (I : DerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf R')))
    (k₀ : (ringedToposTotalLeftPullback _ _ ε').obj I ≅ ringedToposCotangentComplex.{u+1} (Ringed d))
    (hq : IsIso (Ringed q).structureMap) :
    let K := ringedToposCotangentComplex.{u+1} (Ringed t)
    let LP := (unboundedTotalDirectImage ε).obj K
    let A := (ringedToposTotalLeftPullback R R' η).obj LP
    let adj := (derivedPullbackDirectImageAdjunction.{u+1} _ _ ε').derivedAdj
    let adjP := (derivedPullbackDirectImageAdjunction.{u+1} _ _ ε).derivedAdj
    IsIso (adjP.counit.app K) → IsIso (adj.unit.app A) → IsIso (adj.unit.app I) →
    ∃ (β : (unboundedTotalDirectImage ε').obj (ringedToposCotangentComplex.{u+1} (Ringed s)) ⟶ I)
      (δ : I ⟶ A⟦(1 : ℤ)⟧),
      Triangle.mk (ringedToposCotangentDescendedMap ε ε' η (Ringed d) (Ringed q)
        (Ringed t) (Ringed s) cmp e) β δ ∈ distTriang _ := by
  intro K LP A adj adjP hp hua hui
  let θ := ringedToposDerivedPullbackSquareIso ε ε' η (Ringed d) cmp
  let F := ringedToposTotalLeftPullback _ _ (Ringed d)
  let i₀ := θ.app LP ≪≫ F.mapIso (asIso (adjP.counit.app K))
  rw [ringedToposCotangentDescendedMap_apply]
  dsimp only
  rw [← Category.assoc]
  exact chartTowerTriangle_of_units t d s q e (L := ringedToposTotalLeftPullback _ _ ε')
    (R := unboundedTotalDirectImage ε') adj (A := A) (I := I) i₀ k₀ hq

end HodgeAtoms.Stack
