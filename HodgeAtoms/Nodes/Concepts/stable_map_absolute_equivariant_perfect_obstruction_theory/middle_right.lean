module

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

/-- The comparison to the composite intertwines the tower quotient with a map from the composite cotangent complex which factors base change through the enlarged square. -/
theorem towerMiddleRightSquare
    {Z : SemiSimplexCategoryᵒᵖ ⥤ Spaces.AlgSpace.{u}}
    (F : Z ⟶ V) (p : T ⟶ Z)
    (e : RingedToposMorphism.Iso ((Ringed F).comp (Ringed p)) ((Ringed t).comp (Ringed d))) :
    let a := (ringedInverseImage (Ringed d).geometric).map (Ringed t).structureMap
    let b := (Ringed d).structureMap
    ∀ (c : towerStages a.hom b.hom ⋙ towerRightAug a.hom b.hom ⟶
      presheafCotangentAugmentedStages (a.hom ≫ b.hom))
      (r : (cotangentTowerRow.{u+1} a b).X₃ ⟶ cotangentCochainComplexOfSheafMap.{u+1} b),
      IsCotangentTowerComparison.{u+1} a b r →
      ∃ ψ : ringedToposCotangentComplex.{u+1} ((Ringed t).comp (Ringed d)) ⟶
          ringedToposCotangentComplex.{u+1} (Ringed d),
        DerivedCategory.Q.map (towerMiddleCochainMap.{u+1} a b c) ≫
          (cotangentTowerBaseIso (Ringed t) (Ringed d)).hom ≫ ψ =
            DerivedCategory.Q.map (cotangentTowerRow.{u+1} a b).g ≫ DerivedCategory.Q.map r ∧
        ringedToposCotangentBaseChange.{u+1} (Ringed F) ((Ringed t).comp (Ringed d))
          (RingedToposMorphism.id _) (Ringed p)
          (e.trans (ringedToposIsoSymm (RingedToposMorphism.leftUnitor _))) ≫
            ψ =
          ringedToposCotangentBaseChange.{u+1} (Ringed F) (Ringed d) (Ringed t) (Ringed p) e := by
  intro a b c r hr
  let i := RingedToposMorphism.inverseImageCompositionComparison (Ringed t).geometric (Ringed d).geometric
  let s := ((Ringed t).comp (Ringed d)).structureMap
  let k := i.hom.app (SimplicialSpaceEtaleSite.structureSheaf V) ≫ a
  have hk : k ≫ b = s := Category.assoc _ _ _
  refine ⟨cotangentIdentityChange s b k hk, ?_, ?_⟩
  · obtain ⟨u₀, v, hv, he⟩ := towerRelativeIdentityLift a b
    have h : i.inv.app _ ≫ s = a ≫ b := by
      change i.inv.app _ ≫ i.hom.app _ ≫ a ≫ b = _
      simp
    have eq : (cotangentTowerBaseIso (Ringed t) (Ringed d)).hom ≫
        cotangentIdentityChange s b k hk = cotangentIdentityChange (a ≫ b) b a rfl := by
      rw [cotangentIdentityChange_iso (Ringed t) (Ringed d) h]
      apply cotangentIdentityChange_comp
      change i.inv.app _ ≫ i.hom.app _ ≫ a = a
      simp
    rw [eq, he]
    exact towerMiddleQuotient a b c r hr u₀ v hv
  · rw [ringedToposCotangentBaseChange_def, ringedToposCotangentBaseChange_def]
    apply ringedToposCotangentMap_postcomp
    exact towerSquareBaseRing (Ringed t) (Ringed d) (Ringed F) (Ringed p) e

end HodgeAtoms.Stack
