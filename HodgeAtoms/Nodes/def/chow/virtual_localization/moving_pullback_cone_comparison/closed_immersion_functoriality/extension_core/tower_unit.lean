module
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.free.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.variables.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.total_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.chart_middle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.tower_comparisons
public import HodgeAtoms.Nodes.Concepts.cotangent_tower_row_short_exact
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.tower_third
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

/-- Descend the tower triangle across an invertible change of the base ring.
The unit isomorphisms identify both endpoints without fixing the boundary map. -/
theorem chartTowerTriangle_of_units
    {W : SemiSimplexCategoryᵒᵖ ⥤ Spaces.AlgSpace.{u}}
    (s : T ⟶ W) (q : W ⟶ V)
    (e : RingedToposMorphism.Iso ((Ringed t).comp (Ringed d)) ((Ringed q).comp (Ringed s)))
    {C : Type*} [Category* C] [HasShift C ℤ] [HasZeroObject C] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    {L : C ⥤ DerivedCategory.{u+1} (SheafOfModules.{u+1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf T)))}
    {R : DerivedCategory.{u+1} (SheafOfModules.{u+1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf T))) ⥤ C}
    [R.CommShift ℤ] [R.IsTriangulated] (adj : L ⊣ R)
    {A I : C} [IsIso (adj.unit.app A)] [IsIso (adj.unit.app I)]
    (i₀ : L.obj A ≅ (ringedToposTotalLeftPullback _ _ (Ringed d)).obj
      (ringedToposCotangentComplex.{u+1} (Ringed t)))
    (k₀ : L.obj I ≅ ringedToposCotangentComplex.{u+1} (Ringed d))
    (hq : IsIso (Ringed q).structureMap) :
    ∃ (β : R.obj (ringedToposCotangentComplex.{u+1} (Ringed s)) ⟶ I)
      (δ : I ⟶ A⟦(1 : ℤ)⟧),
      Triangle.mk (adj.homEquiv A _ (i₀.hom ≫
        ringedToposCotangentBaseChange.{u+1} (Ringed t) (Ringed s) (Ringed q) (Ringed d) e))
        β δ ∈ distTriang C := by
  let a := (ringedInverseImage (Ringed d).geometric).map (Ringed t).structureMap
  let b := (Ringed d).structureMap
  obtain ⟨r, hr⟩ := exists_cotangentTowerComparison a b
  obtain ⟨ζ, hζ, hi⟩ := exists_cotangentTowerPullbackDerivedIso (Ringed t).structureMap (Ringed d)
  have hri := cotangentTowerComparison_isIso t d r hr
  obtain ⟨j, hj, _⟩ := chartTowerMiddle t d s q e hq r ζ hr hζ
  let row := cotangentTowerRow.{u+1} a b
  let i := i₀ ≪≫ asIso ζ
  let k := asIso (adj.unit.app I) ≪≫ R.mapIso (k₀ ≪≫ (asIso (Q.map r)).symm)
  let β := R.map (j.inv ≫ Q.map row.g) ≫ k.inv
  have step := chartTriangle_of_totalSite adj i j k
    (f := Q.map row.f) (g := Q.map row.g)
    (δ := (triangleOfSES (cotangentTowerRow_shortExact a b)).mor₃)
    (triangleOfSES_distinguished (cotangentTowerRow_shortExact a b))
    (i₀.hom ≫ ringedToposCotangentBaseChange.{u+1} (Ringed t) (Ringed s) (Ringed q) (Ringed d) e)
    β (by
      change (i₀.hom ≫ ζ) ≫ _ = _
      rw [Category.assoc]
      exact congrArg (i₀.hom ≫ ·) hj)
    (by dsimp only [β]; rw [Category.assoc, Iso.inv_hom_id, Category.comp_id])
  exact ⟨β, _, step⟩

end HodgeAtoms.Stack
