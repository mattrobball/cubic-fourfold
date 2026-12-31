module

import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.middle_assembly.api
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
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

/-- The middle polynomial tower term identifies with the composite cotangent complex, intertwining the pullback comparison and the base change along a square through the composite. -/
theorem cotangentTowerMiddleComparison
    {Z : SemiSimplexCategoryᵒᵖ ⥤ Spaces.AlgSpace.{u}}
    (F : Z ⟶ V) (p : T ⟶ Z)
    (e : RingedToposMorphism.Iso ((Ringed F).comp (Ringed p)) ((Ringed t).comp (Ringed d))) :
    let a := (ringedInverseImage (Ringed d).geometric).map (Ringed t).structureMap
    let b := (Ringed d).structureMap
    ∀ (r : (cotangentTowerRow.{u+1} a b).X₃ ⟶ cotangentCochainComplexOfSheafMap.{u+1} b)
      (ζ : (ringedToposTotalLeftPullback _ _ (Ringed d)).obj (DerivedCategory.Q.obj
          (cotangentCochainComplexOfSheafMap.{u+1} (Ringed t).structureMap)) ⟶
        DerivedCategory.Q.obj (cotangentTowerRow.{u+1} a b).X₁),
      IsCotangentTowerComparison.{u+1} a b r →
      IsCotangentTowerPullbackDerivedMap.{u+1} (Ringed t).structureMap (Ringed d) ζ →
      let row := cotangentTowerRow.{u+1} a b
      ∃ l : DerivedCategory.Q.obj row.X₂ ≅ ringedToposCotangentComplex.{u+1} ((Ringed t).comp (Ringed d)),
        ζ ≫ DerivedCategory.Q.map row.f ≫ l.hom = cechCompositeCotangentMap t d ∧
        ringedToposCotangentBaseChange.{u+1} (Ringed F) ((Ringed t).comp (Ringed d))
          (RingedToposMorphism.id _) (Ringed p)
          (e.trans (ringedToposIsoSymm (RingedToposMorphism.leftUnitor _))) ≫
            l.inv ≫ DerivedCategory.Q.map row.g ≫ DerivedCategory.Q.map r =
          ringedToposCotangentBaseChange.{u+1} (Ringed F) (Ringed d) (Ringed t) (Ringed p) e := by
  exact cotangentTowerMiddleComparison_of_squares t d F p e

end HodgeAtoms.Stack
