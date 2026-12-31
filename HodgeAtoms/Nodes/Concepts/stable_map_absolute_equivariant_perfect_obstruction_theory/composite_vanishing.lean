module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cech_triangle.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.triangle.api

import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.middle_left
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.middle_quasi
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.variables.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.tower_third
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.composite_base.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.composite_tower
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.free.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.kappa.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change.api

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


/-- For a square over the identity, the direct image of the cotangent
base change is invertible if the relative complex of the source map
has zero direct image. -/
theorem cotangentBaseChange_directImage_of_relative_zero
    {C : Type (u+1)} [SmallCategory C] {J : GrothendieckTopology C}
    {R : Sheaf J CommRingCat.{u+1}}
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf R))]
    (ε : RingedToposMorphism R (SimplicialSpaceEtaleSite.structureSheaf T))
    (G : RingedToposMorphism (SimplicialSpaceEtaleSite.structureSheaf V)
      (SimplicialSpaceEtaleSite.structureSheaf T))
    (e : RingedToposMorphism.Iso ((Ringed t).comp (Ringed d))
      ((RingedToposMorphism.id _).comp G))
    (hz : Limits.IsZero ((unboundedTotalDirectImage ε).obj
      (ringedToposCotangentComplex.{u+1} (Ringed d)))) :
    IsIso ((unboundedTotalDirectImage ε).map
      (ringedToposCotangentBaseChange.{u+1} (Ringed t) G (RingedToposMorphism.id _) (Ringed d) e)) := by
  let a := (ringedInverseImage (Ringed d).geometric).map (Ringed t).structureMap
  let b := (Ringed d).structureMap
  let row := cotangentTowerRow.{u+1} a b
  obtain ⟨r, hr⟩ := exists_cotangentTowerComparison.{u+1} a b
  obtain ⟨ζ, hζ, hiζ⟩ := exists_cotangentTowerPullbackDerivedIso.{u+1} (Ringed t).structureMap (Ringed d)
  obtain ⟨c⟩ := towerMiddleAugmentedMap a.hom b.hom
  let base := RingedToposMorphism.squareBaseRingMap (Ringed t) G
    (RingedToposMorphism.id _) (Ringed d) e
  have hi : IsIso base.val := squareBaseRingMap_isIso _ _ _ _ e
    ((RingedToposMorphism.inverseImageIdentityComparison _).app _).isIso_hom
  let k := asIso base.val
  have hk : k.hom ≫ G.structureMap = a ≫ b := base.property.symm
  have hc := towerMiddleCochainMap_quasiIso t d c
  let l := asIso (DerivedCategory.Q.map (towerMiddleCochainMap a b c)) ≪≫
    cotangentTowerBaseChangeIso (a ≫ b) G.structureMap k hk
  refine towerDirectImage_first_isIso_of_isZero ε (cotangentTowerRow_shortExact a b)
    ζ l (DerivedCategory.Q.map r) _ hiζ
      (cotangentTowerComparison_isIso t d r hr) ?_ hz
  rw [ringedToposCotangentBaseChange_def]
  exact towerMiddleLeftSquare t d G.structureMap k hk c ζ hζ

end HodgeAtoms.Stack
