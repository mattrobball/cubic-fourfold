module

public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.identity_change.api
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cech_triangle.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.triangle.api

public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.middle_iso

import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.right_post.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.right_lift.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.right_ring
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.right_quotient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change.api

import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.left_post.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.middle_left
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.middle_quasi
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.middle.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.composite_base.api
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


/-- The two arrows of the tower over a square with invertible base structure map. -/
theorem chartTowerMiddle
    {W : SemiSimplexCategoryᵒᵖ ⥤ Spaces.AlgSpace.{u}}
    (s : T ⟶ W) (q : W ⟶ V)
    (e : RingedToposMorphism.Iso ((Ringed t).comp (Ringed d)) ((Ringed q).comp (Ringed s)))
    (hq : IsIso (Ringed q).structureMap) :
    let m := RingedToposMorphism.squareBaseRingMap (Ringed t) (Ringed s) (Ringed q) (Ringed d) e
    let a := (ringedInverseImage (Ringed d).geometric).map (Ringed t).structureMap
    let b := (Ringed d).structureMap
    ∀ (r : (cotangentTowerRow.{u+1} a b).X₃ ⟶ cotangentCochainComplexOfSheafMap.{u+1} b)
      (ζ : (ringedToposTotalLeftPullback _ _ (Ringed d)).obj (DerivedCategory.Q.obj
          (cotangentCochainComplexOfSheafMap.{u+1} (Ringed t).structureMap)) ⟶
        DerivedCategory.Q.obj (cotangentTowerRow.{u+1} a b).X₁),
      IsCotangentTowerComparison.{u+1} a b r →
      IsCotangentTowerPullbackDerivedMap.{u+1} (Ringed t).structureMap (Ringed d) ζ →
      let row := cotangentTowerRow.{u+1} a b
      ∃ j : DerivedCategory.Q.obj row.X₂ ≅ ringedToposCotangentComplex.{u+1} (Ringed s),
        ζ ≫ DerivedCategory.Q.map row.f ≫ j.hom =
          ringedToposCotangentBaseChange.{u+1} (Ringed t) (Ringed s) (Ringed q) (Ringed d) e ∧
        ∀ (z : (ringedInverseImage (Ringed s).geometric).obj
            (SimplicialSpaceEtaleSite.structureSheaf W) ⟶ (ringedInverseImage (Ringed d).geometric).obj
            (SimplicialSpaceEtaleSite.structureSheaf U))
          (hz : z ≫ b = (Ringed s).structureMap), m.val ≫ z = a →
          j.inv ≫ DerivedCategory.Q.map row.g ≫ DerivedCategory.Q.map r =
            cotangentIdentityChange (Ringed s).structureMap b z hz := by
  intro m a b r ζ hr hζ row
  have : IsIso m.val := squareBaseRingMap_isIso _ _ _ _ e hq
  let k := asIso m.val
  have h : k.hom ≫ (Ringed s).structureMap = a ≫ b := m.property.symm
  obtain ⟨c⟩ := towerMiddleAugmentedMap a.hom b.hom
  have hc := towerMiddleCochainMap_quasiIso t d c
  let j := asIso (DerivedCategory.Q.map (towerMiddleCochainMap.{u+1} a b c)) ≪≫
    cotangentTowerBaseChangeIso (a ≫ b) (Ringed s).structureMap k h
  refine ⟨j, ?_, ?_⟩
  · rw [ringedToposCotangentBaseChange_def]
    exact towerMiddleLeftSquare t d (Ringed s).structureMap k h c ζ hζ
  · intro z hz he
    rw [← cancel_epi j.hom, j.hom_inv_id_assoc]
    obtain ⟨u₀, v, hv, hv'⟩ := towerRelativeIdentityLift a b
    dsimp only [j, Iso.trans_hom, asIso_hom]
    rw [Category.assoc, towerBaseChangeIso_hom,
      cotangentIdentityChange_comp _ _ _ _ _ a h hz rfl he, hv']
    exact (towerMiddleQuotient a b c r hr u₀ v hv).symm

end HodgeAtoms.Stack
