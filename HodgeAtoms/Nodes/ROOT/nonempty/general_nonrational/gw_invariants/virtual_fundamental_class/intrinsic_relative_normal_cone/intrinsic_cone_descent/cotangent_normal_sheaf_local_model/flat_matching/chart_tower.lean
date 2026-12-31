module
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
Only the immersion comparison and the degree minus one boundary need to be tested. -/
theorem chartTowerTriangle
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
    [(L.obj I).IsLE (-1)]
    (i₀ : L.obj A ≅ (ringedToposTotalLeftPullback _ _ (Ringed d)).obj
      (ringedToposCotangentComplex.{u+1} (Ringed t)))
    (k₀ : L.obj I ≅ ringedToposCotangentComplex.{u+1} (Ringed d))
    (β : R.obj (ringedToposCotangentComplex.{u+1} (Ringed s)) ⟶ I)
    (δ : I ⟶ A⟦(1 : ℤ)⟧)
    (hq : IsIso (Ringed q).structureMap) :
    let m := RingedToposMorphism.squareBaseRingMap (Ringed t) (Ringed s) (Ringed q) (Ringed d) e
    let a := (ringedInverseImage (Ringed d).geometric).map (Ringed t).structureMap
    let b := (Ringed d).structureMap
    ∀ (r : (cotangentTowerRow.{u+1} a b).X₃ ⟶ cotangentCochainComplexOfSheafMap.{u+1} b)
      (ζ : (ringedToposTotalLeftPullback _ _ (Ringed d)).obj (DerivedCategory.Q.obj
          (cotangentCochainComplexOfSheafMap.{u+1} (Ringed t).structureMap)) ⟶
        DerivedCategory.Q.obj (cotangentTowerRow.{u+1} a b).X₁),
      (hr : IsCotangentTowerComparison.{u+1} a b r) →
      IsCotangentTowerPullbackDerivedMap.{u+1} (Ringed t).structureMap (Ringed d) ζ →
      ∀ [_hζi : IsIso ζ],
      let row := cotangentTowerRow.{u+1} a b
      letI := cotangentTowerComparison_isIso t d r hr
      let i := i₀ ≪≫ asIso ζ
      let k := k₀ ≪≫ (asIso (Q.map r)).symm
      ∀ [_hx : (Q.obj row.X₁).IsGE 0]
        (z : (ringedInverseImage (Ringed s).geometric).obj
            (SimplicialSpaceEtaleSite.structureSheaf W) ⟶
            (ringedInverseImage (Ringed d).geometric).obj
            (SimplicialSpaceEtaleSite.structureSheaf U))
        (hz : z ≫ b = (Ringed s).structureMap), m.val ≫ z = a →
        L.map β ≫ k₀.hom = adj.counit.app _ ≫ cotangentIdentityChange (Ringed s).structureMap b z hz →
        (letI := adj.leftAdjointCommShift ℤ
         let H := DerivedCategory.homologyFunctor (SheafOfModules.{u+1}
           (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf T))) (-1)
         H.map (L.map δ ≫ (L.commShiftIso 1).hom.app A ≫ i.hom⟦(1 : ℤ)⟧') =
           H.map (k.hom ≫ (triangleOfSES (cotangentTowerRow_shortExact a b)).mor₃)) →
        Triangle.mk (adj.homEquiv A _ (i₀.hom ≫
          ringedToposCotangentBaseChange.{u+1} (Ringed t) (Ringed s) (Ringed q) (Ringed d) e))
          β δ ∈ distTriang C := by
  intro m a b r ζ hr hζ hζi row i k hx z hz he hb hd
  have hi := cotangentTowerComparison_isIso t d r hr
  obtain ⟨j, hj, hj'⟩ := chartTowerMiddle t d s q e hq r ζ hr hζ
  refine chartTriangle_of_tower_comparisons adj i j k
    (f := Q.map row.f) (g := Q.map row.g)
    (δ := (triangleOfSES (cotangentTowerRow_shortExact a b)).mor₃)
    (triangleOfSES_distinguished (cotangentTowerRow_shortExact a b)) _ β δ ?_ ?_ hd
  · change (i₀.hom ≫ ζ) ≫ _ = _
    rw [Category.assoc]
    exact congrArg (i₀.hom ≫ ·) hj
  · rw [← cancel_mono (Q.map r), Category.assoc, Category.assoc, Category.assoc]
    have hk : k.hom ≫ Q.map r = k₀.hom := by
      change (k₀.hom ≫ inv (Q.map r)) ≫ Q.map r = _
      simp
    rw [hk, hb]
    exact congrArg (adj.counit.app _ ≫ ·) (hj' z hz he).symm

end HodgeAtoms.Stack
