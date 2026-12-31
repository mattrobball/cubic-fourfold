module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cech_triangle.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.triangle.api

public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.middle_iso

import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.left_base
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.left_assembly.api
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

/-- After a base ring isomorphism the first tower arrow followed by the comparison on composite differentials is the cotangent map induced by the second morphism. -/
theorem towerMiddleLeftSquare
    {A : Sheaf (SimplicialSpaceEtaleSite.topology T) CommRingCat.{u+1}}
    (s : A ⟶ SimplicialSpaceEtaleSite.structureSheaf T)
    (k : (ringedInverseImage (Ringed d).geometric).obj
      ((ringedInverseImage (Ringed t).geometric).obj (SimplicialSpaceEtaleSite.structureSheaf V)) ≅ A)
    (h : k.hom ≫ s = (ringedInverseImage (Ringed d).geometric).map (Ringed t).structureMap ≫
      (Ringed d).structureMap) :
    let a := (ringedInverseImage (Ringed d).geometric).map (Ringed t).structureMap
    let b := (Ringed d).structureMap
    ∀ (c : towerStages a.hom b.hom ⋙ towerRightAug a.hom b.hom ⟶
      presheafCotangentAugmentedStages (a.hom ≫ b.hom))
      (ζ : (ringedToposTotalLeftPullback _ _ (Ringed d)).obj (DerivedCategory.Q.obj
          (cotangentCochainComplexOfSheafMap.{u+1} (Ringed t).structureMap)) ⟶
        DerivedCategory.Q.obj (cotangentTowerRow.{u+1} a b).X₁),
      IsCotangentTowerPullbackDerivedMap.{u+1} (Ringed t).structureMap (Ringed d) ζ →
      ζ ≫ DerivedCategory.Q.map (cotangentTowerRow.{u+1} a b).f ≫
          DerivedCategory.Q.map (towerMiddleCochainMap.{u+1} a b c) ≫
          (cotangentTowerBaseChangeIso (a ≫ b) s k h).hom =
        ringedToposCotangentMap (Ringed t).structureMap s (Ringed d) k.hom h.symm := by
  intro a b c ζ hζ
  rw [← Category.assoc (DerivedCategory.Q.map (cotangentTowerRow.{u+1} a b).f),
    ← Category.assoc, towerMiddleCompositeTransfer.{u+1} (Ringed t).structureMap (Ringed d) c ζ hζ]
  exact towerCotangentMap_baseIso.{u+1} (Ringed t).structureMap (Ringed d) s k h

end HodgeAtoms.Stack
