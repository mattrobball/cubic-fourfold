module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.tower_unit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.ringed_descent
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.free.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.variables.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.total_descent
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cech_triangle.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.triangle.api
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

/-- Descend the cotangent tower with the second map given by the compatible
change of base on the same simplicial site. -/
theorem chartTowerDescendedChange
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
    (z : (ringedInverseImage (Ringed s).geometric).obj
      (SimplicialSpaceEtaleSite.structureSheaf W) ⟶
      (ringedInverseImage (Ringed d).geometric).obj (SimplicialSpaceEtaleSite.structureSheaf U))
    (hz : z ≫ (Ringed d).structureMap = (Ringed s).structureMap)
    (hm : (RingedToposMorphism.squareBaseRingMap (Ringed t) (Ringed s) (Ringed q) (Ringed d) e).val ≫ z =
      (ringedInverseImage (Ringed d).geometric).map (Ringed t).structureMap)
    (hq : IsIso (Ringed q).structureMap) :
    let K := ringedToposCotangentComplex.{u+1} (Ringed t)
    let LP := (unboundedTotalDirectImage ε).obj K
    let A := (ringedToposTotalLeftPullback R R' η).obj LP
    let adj := (derivedPullbackDirectImageAdjunction.{u+1} _ _ ε').derivedAdj
    let adjP := (derivedPullbackDirectImageAdjunction.{u+1} _ _ ε).derivedAdj
    IsIso (adjP.counit.app K) → IsIso (adj.unit.app A) →
    ∃ δ : (unboundedTotalDirectImage ε').obj (ringedToposCotangentComplex.{u+1} (Ringed d)) ⟶ A⟦(1 : ℤ)⟧,
      Triangle.mk (ringedToposCotangentDescendedMap ε ε' η (Ringed d) (Ringed q)
        (Ringed t) (Ringed s) cmp e) ((unboundedTotalDirectImage ε').map
          (cotangentIdentityChange (Ringed s).structureMap (Ringed d).structureMap z hz)) δ ∈ distTriang _ := by
  intro K LP A adj adjP hp hua
  let θ := ringedToposDerivedPullbackSquareIso ε ε' η (Ringed d) cmp
  let F := ringedToposTotalLeftPullback _ _ (Ringed d)
  let i₀ := θ.app LP ≪≫ F.mapIso (asIso (adjP.counit.app K))
  rw [ringedToposCotangentDescendedMap_apply]
  dsimp only
  rw [← Category.assoc]
  let a := (ringedInverseImage (Ringed d).geometric).map (Ringed t).structureMap
  let b := (Ringed d).structureMap
  obtain ⟨r, hr⟩ := exists_cotangentTowerComparison a b
  obtain ⟨ζ, hζ, hi⟩ := exists_cotangentTowerPullbackDerivedIso (Ringed t).structureMap (Ringed d)
  have hri := cotangentTowerComparison_isIso t d r hr
  obtain ⟨j, hj, hj₂⟩ := chartTowerMiddle t d s q e hq r ζ hr hζ
  let row := cotangentTowerRow.{u+1} a b
  let i := i₀ ≪≫ asIso ζ
  let R₀ := unboundedTotalDirectImage ε'
  let k := R₀.mapIso (asIso (Q.map r)).symm
  let β := R₀.map (cotangentIdentityChange (Ringed s).structureMap (Ringed d).structureMap z hz)
  have step := chartTriangle_of_totalSite adj i j k
    (f := Q.map row.f) (g := Q.map row.g)
    (δ := (triangleOfSES (cotangentTowerRow_shortExact a b)).mor₃)
    (triangleOfSES_distinguished (cotangentTowerRow_shortExact a b))
    (i₀.hom ≫ ringedToposCotangentBaseChange.{u+1} (Ringed t) (Ringed s) (Ringed q) (Ringed d) e)
    β (by
      change (i₀.hom ≫ ζ) ≫ _ = _
      rw [Category.assoc]
      exact congrArg (i₀.hom ≫ ·) hj)
    (by
      have eq := hj₂ z hz hm
      change R₀.map _ ≫ R₀.map (inv (Q.map r)) = R₀.map _
      rw [← eq, ← Functor.map_comp, Category.assoc, Category.assoc, IsIso.hom_inv_id, Category.comp_id])
  exact ⟨_, step⟩

end HodgeAtoms.Stack
