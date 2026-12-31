module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso.simplicialStructureSheafMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso.simplicialStructureSheafMap.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.underlying_inverse_image_identification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comparison_helpers
public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Opposite Limits MonoidalCategory CartesianMonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans

universe w u

section RingedSquareHelper

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

set_option backward.isDefEq.respectTransparency false in
theorem simplicialRingedToposMorphism_underlying_transpose
    {A B : SemiSimplexCategoryᵒᵖ ⥤ TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}}
    (m : A ⟶ B) (U : (SimplicialSpaceEtaleSite B)ᵒᵖ)
    (x : (SimplicialSpaceEtaleSite.structureSheaf B).obj.obj U) :
    let : @BraidedCategory (Sheaf (SimplicialSpaceEtaleSite.topology B) (Type (u + 1))) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    let : @BraidedCategory (Sheaf (SimplicialSpaceEtaleSite.topology A) (Type (u + 1))) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    let UB := (Sheaf.sheafCommRingEquivCommRingObj.{u + 1, u + 1} (SimplicialSpaceEtaleSite.topology B)).functor ⋙
      CommRingObjCat.forget _
    let UA := (Sheaf.sheafCommRingEquivCommRingObj.{u + 1, u + 1} (SimplicialSpaceEtaleSite.topology A)).functor ⋙
      CommRingObjCat.forget _
    (((Ringed m).geometric.adj.homEquiv
      (UB.obj (SimplicialSpaceEtaleSite.structureSheaf B))
      (UA.obj (SimplicialSpaceEtaleSite.structureSheaf A))
      ((Sheaf.RingedToposMorphism.underlyingInverseImageIdentification (Ringed m).geometric).hom.app _ ≫
        UA.map (Ringed m).structureMap)).hom.app U) x =
      ((simplicialStructureSheafMap m).hom.app U) x := by
  let : @BraidedCategory (Sheaf (SimplicialSpaceEtaleSite.topology B) (Type (u + 1))) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : @BraidedCategory (Sheaf (SimplicialSpaceEtaleSite.topology A) (Type (u + 1))) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let := (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism m).1
  let := (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism m).2
  let UB := (Sheaf.sheafCommRingEquivCommRingObj.{u + 1, u + 1} (SimplicialSpaceEtaleSite.topology B)).functor ⋙
    CommRingObjCat.forget _
  let UA := (Sheaf.sheafCommRingEquivCommRingObj.{u + 1, u + 1} (SimplicialSpaceEtaleSite.topology A)).functor ⋙
    CommRingObjCat.forget _
  have hk : (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction (Ringed m).geometric).homEquiv
      _ _ (Ringed m).structureMap =
      simplicialStructureSheafMap m ≫
        (SimplicialSpaceEtaleSite.ringedDirectImageIsoGeneral m
          (SimplicialSpaceEtaleSite.structureSheaf A)).1.hom := by
    rw [simplicialStructureSheafMap_def]
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hagr := (Sheaf.RingedToposMorphism.ringedHomEquivalenceUnderlyingAgreement
    (Ringed m).geometric (SimplicialSpaceEtaleSite.structureSheaf B)
    (SimplicialSpaceEtaleSite.structureSheaf A)).2
    (simplicialStructureSheafMap m ≫
      (SimplicialSpaceEtaleSite.ringedDirectImageIsoGeneral m
        (SimplicialSpaceEtaleSite.structureSheaf A)).1.hom)
  rw [← hk, Equiv.symm_apply_apply, hk] at hagr
  have hagr' := congrArg
    ((Ringed m).geometric.adj.homEquiv
      (UB.obj (SimplicialSpaceEtaleSite.structureSheaf B))
      (UA.obj (SimplicialSpaceEtaleSite.structureSheaf A))) hagr
  rw [Equiv.apply_symm_apply] at hagr'
  have hval := ConcreteCategory.congr_hom (CC := fun X ↦ X)
    (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hagr') U) x
  refine hval.trans ?_
  exact (SimplicialSpaceEtaleSite.ringedDirectImageIsoGeneral m
    (SimplicialSpaceEtaleSite.structureSheaf A)).2.down U
      (((simplicialStructureSheafMap m).hom.app U) x)

end RingedSquareHelper

end HodgeAtoms.Stack
