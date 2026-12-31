module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso.ringedComp_underlying_transpose
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso.simplicialRingedToposMorphism_underlying_transpose
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.composition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.underlying_inverse_image_identification
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso.simplicialStructureSheafMap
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
theorem simplicialRingedComp_eval
    {A B C : SemiSimplexCategoryᵒᵖ ⥤ TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}}
    (m₁ : B ⟶ C) (m₂ : A ⟶ B) (U : (SimplicialSpaceEtaleSite C)ᵒᵖ)
    (x : (SimplicialSpaceEtaleSite.structureSheaf C).obj.obj U) :
    let : @BraidedCategory (Sheaf (SimplicialSpaceEtaleSite.topology C) (Type (u + 1))) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    let : @BraidedCategory (Sheaf (SimplicialSpaceEtaleSite.topology A) (Type (u + 1))) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    let UC := (Sheaf.sheafCommRingEquivCommRingObj.{u + 1, u + 1} (SimplicialSpaceEtaleSite.topology C)).functor ⋙
      CommRingObjCat.forget _
    let UA := (Sheaf.sheafCommRingEquivCommRingObj.{u + 1, u + 1} (SimplicialSpaceEtaleSite.topology A)).functor ⋙
      CommRingObjCat.forget _
    let φ := (Ringed m₁).comp (Ringed m₂)
    ((φ.geometric.adj.homEquiv (UC.obj (SimplicialSpaceEtaleSite.structureSheaf C))
      (UA.obj (SimplicialSpaceEtaleSite.structureSheaf A))
      ((Sheaf.RingedToposMorphism.underlyingInverseImageIdentification φ.geometric).hom.app _ ≫
        UA.map φ.structureMap)).hom.app U) x =
      ((simplicialStructureSheafMap m₂).hom.app (op (SimplicialSpaceEtaleSite.pullbackObj m₁ U.unop)))
        (((simplicialStructureSheafMap m₁).hom.app U) x) := by
  let : @BraidedCategory (Sheaf (SimplicialSpaceEtaleSite.topology C) (Type (u + 1))) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : @BraidedCategory (Sheaf (SimplicialSpaceEtaleSite.topology B) (Type (u + 1))) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : @BraidedCategory (Sheaf (SimplicialSpaceEtaleSite.topology A) (Type (u + 1))) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let UC := (Sheaf.sheafCommRingEquivCommRingObj.{u + 1, u + 1} (SimplicialSpaceEtaleSite.topology C)).functor ⋙
    CommRingObjCat.forget _
  let UB := (Sheaf.sheafCommRingEquivCommRingObj.{u + 1, u + 1} (SimplicialSpaceEtaleSite.topology B)).functor ⋙
    CommRingObjCat.forget _
  let UA := (Sheaf.sheafCommRingEquivCommRingObj.{u + 1, u + 1} (SimplicialSpaceEtaleSite.topology A)).functor ⋙
    CommRingObjCat.forget _
  dsimp only
  rw [ringedComp_underlying_transpose (Ringed m₁) (Ringed m₂)]
  change (((Ringed m₂).geometric.adj.homEquiv (UB.obj _) (UA.obj _)
      ((Sheaf.RingedToposMorphism.underlyingInverseImageIdentification (Ringed m₂).geometric).hom.app _ ≫
        UA.map (Ringed m₂).structureMap)).hom.app (op (SimplicialSpaceEtaleSite.pullbackObj m₁ U.unop)))
    ((((Ringed m₁).geometric.adj.homEquiv (UC.obj _) (UB.obj _)
      ((Sheaf.RingedToposMorphism.underlyingInverseImageIdentification (Ringed m₁).geometric).hom.app _ ≫
        UB.map (Ringed m₁).structureMap)).hom.app U) x) = _
  rw [simplicialRingedToposMorphism_underlying_transpose m₁ U x,
    simplicialRingedToposMorphism_underlying_transpose m₂ (op (SimplicialSpaceEtaleSite.pullbackObj m₁ U.unop))]

end RingedSquareHelper

end HodgeAtoms.Stack
