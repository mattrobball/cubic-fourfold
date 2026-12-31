module
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
import all HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_canonical
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

universe u
attribute [local instance] smallEtaleHasDerivedCategory cechSiteHasDerivedCategory _root_.Child1
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

private theorem bigJFixed_boundary_image
    {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ]
    (R : C ⥤ D) [R.CommShift ℤ] {H Z : C} {K G M : D}
    (r : R.obj H ≅ G) (f : G ⟶ K⟦(1 : ℤ)⟧) (j : K ⟶ M)
    (w : M ⟶ R.obj Z) (δ : H ⟶ Z⟦(1 : ℤ)⟧)
    (eq : (r.hom ≫ f ≫ j⟦(1 : ℤ)⟧') ≫ w⟦(1 : ℤ)⟧' =
      R.map δ ≫ (R.commShiftIso 1).hom.app _) :
    f ≫ (j ≫ w)⟦(1 : ℤ)⟧' ≫ (R.commShiftIso 1).inv.app Z = r.inv ≫ R.map δ := by
  apply (cancel_epi r.hom).mp
  rw [r.hom_inv_id_assoc, Functor.map_comp, ← Category.assoc, ← Category.assoc,
    ← Category.assoc, Category.assoc r.hom f, eq, Category.assoc, Iso.hom_inv_id_app]
  exact Category.comp_id _

private theorem bigJFixed_tower_connecting
    {X B : StackInGroupoids.{0}} {g : StackInGroupoids.Hom X B}
    (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B) (G : RelativeDmCotangentPresentation g)
    {V : SemiSimplexCategoryᵒᵖ ⥤ Spaces.AlgSpace.{0}}
    (t : representedSmoothCech B hB G.base ⟶ V) :
    let d := presentationCechMap hX hB G
    let a := (ringedInverseImage (Ringed d).geometric).map (Ringed t).structureMap
    let b := (Ringed d).structureMap
    let ε := relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) G.source hX
    let R := unboundedTotalDirectImage ε
    letI : R.CommShift ℤ := unboundedTotalDirectImageCommShift ε
    cechTowerConnecting hX hB G t =
      R.map (DerivedCategory.triangleOfSES (cotangentTowerRow_shortExact a b)).mor₃ ≫
        (R.commShiftIso 1).hom.app _ := by
  rfl

/-- Move the shift inside the direct image of the first tower term and
remove the invertible comparison with the third term from the source. -/
theorem bigJFixed_tower_boundary
    {X B : StackInGroupoids.{0}} {g : StackInGroupoids.Hom X B}
    (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B) (G : RelativeDmCotangentPresentation g)
    {V : SemiSimplexCategoryᵒᵖ ⥤ Spaces.AlgSpace.{0}}
    (t : representedSmoothCech B hB G.base ⟶ V) :
    let d := presentationCechMap hX hB G
    let a := (ringedInverseImage (Ringed d).geometric).map (Ringed t).structureMap
    let b := (Ringed d).structureMap
    let ε := relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) G.source hX
    let R := unboundedTotalDirectImage ε
    letI : R.CommShift ℤ := unboundedTotalDirectImageCommShift ε
    let row := cotangentTowerRow.{1} a b
    ∀ {K M Y : DerivedCategory (SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))}
      (r : R.obj (DerivedCategory.Q.obj row.X₃) ≅ Y)
      (f : Y ⟶ K⟦(1 : ℤ)⟧) (j : K ⟶ M)
      (w : M ⟶ R.obj (DerivedCategory.Q.obj row.X₁)),
      (r.hom ≫ f ≫ j⟦(1 : ℤ)⟧') ≫ w⟦(1 : ℤ)⟧' = cechTowerConnecting hX hB G t →
      f ≫ (j ≫ w)⟦(1 : ℤ)⟧' ≫ (R.commShiftIso 1).inv.app (DerivedCategory.Q.obj row.X₁) =
        r.inv ≫ R.map (DerivedCategory.triangleOfSES (cotangentTowerRow_shortExact a b)).mor₃ := by
  intro d a b ε R row K M Y r f j w eq
  let : R.CommShift ℤ := unboundedTotalDirectImageCommShift ε
  exact bigJFixed_boundary_image R r f j w
    (DerivedCategory.triangleOfSES (cotangentTowerRow_shortExact a b)).mor₃
    (eq.trans (bigJFixed_tower_connecting hX hB G t))

end HodgeAtoms.Stack
