module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cech_triangle.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.triangle.api

import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.third_iso.api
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

/-- The comparison from the third polynomial tower term on the total site to the cotangent complex of the second map is a quasi-isomorphism. -/
theorem cotangentTowerComparison_isIso
    :
    let a := (ringedInverseImage (Ringed d).geometric).map (Ringed t).structureMap
    let b := (Ringed d).structureMap
    ∀ (r : (cotangentTowerRow.{u+1} a b).X₃ ⟶ cotangentCochainComplexOfSheafMap.{u+1} b), IsCotangentTowerComparison.{u+1} a b r → IsIso (DerivedCategory.Q.map r) := by
  intro a b r hr
  exact towerThirdSheaf_isIso a b r hr

end HodgeAtoms.Stack
